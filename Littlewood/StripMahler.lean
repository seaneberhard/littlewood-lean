module

public import Littlewood.StripEndpoints
public import Littlewood.StripRowMean
public import Littlewood.DiagramFaceRemainder

@[expose] public section

/-! Averaging the strip-fibre inequalities proves the two remaining
single-scale estimates for nonwide noninterval diagrams. -/
noncomputable section
open Polynomial MeasureTheory Real Finset
namespace Littlewood.Diagrams
namespace Strip

theorem row_continuous (S : Finset ℤ) : Continuous (rowSum S) :=
  continuous_finsetSum _ fun m _ => (fourier m).continuous

private theorem good {f : Torus → ℝ} (c : Continuous f) (p : ∀ v,0<f v) : finiteLog torusHaar f :=
  ⟨.of_forall p,(c.log fun v => (p v).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

private theorem add_mean {f g : Torus → ℝ} (fc : Continuous f) (gc : Continuous g)
    (fp : ∀ v,0 ≤ f v) (gp : ∀ v,0 ≤ g v) (sp : ∀ v,0<f v+g v) :
    geometricMean torusHaar f+geometricMean torusHaar g ≤ geometricMean torusHaar (fun v => f v+g v) :=
  circle_geometricMean_add_le fc.measurable gc.measurable (.of_forall fp) (.of_forall gp)
    (good (fc.add gc) sp) (.of_forall fun _ => le_rfl)

private theorem chart_fibres {G : Diagram} (P : StripPresentation G) {s : ℝ} (sp : 0<s) :
    ∃ H : Torus → ℝ, finiteLog torusHaar H ∧ geometricMean torusHaar H=G.regularizedMahler (s^2) ∧
      ∀ᵐ v ∂torusHaar, squareMean P.n P.i P.j (rowSum P.rows v) (fourier 1 v) s=H v := by
  let φ := edgeCoords (P.n:ℤ) P.q 0 1
  have np : 0<(P.n:ℤ) := by exact_mod_cast P.pos
  obtain ⟨_,fg,mean,fibres⟩ := G.disintegrate_chart φ (chart_preserves _ _ np) (sq_nonneg s)
  refine ⟨_,fg,mean,?_⟩
  let W : ℂ[X] := 1-X^P.n
  have den : EndpointDenominator (P.n+1) W := by
    simpa only [W,C_1,one_mul] using EndpointDenominator.binomial (n := P.n+1) 1 (by simp) P.n P.pos (by omega)
  have nz : ∀ᵐ x ∂torusHaar,1-fourier (P.n:ℤ) x ≠ 0 := by
    have sm := (Measure.measurePreserving_zsmul torusHaar np.ne').quasiMeasurePreserving.ae nonzero_character_ae
    simpa only [fourier_apply,one_zsmul] using sm
  filter_upwards [fibres] with v eq
  rw [← eq]
  let U := numerator P.n P.i P.j (rowSum P.rows v) (fourier 1 v)
  have clean : (fun x => s^2+‖G.eval (φ (v,x))‖^2) =ᵐ[torusHaar] (fun x => s^2+‖quotientValue U W x‖^2) := by
    filter_upwards [nz] with x hx
    rw [P.eval v x hx,norm_div,norm_mul,norm_character,one_mul]
    simp only [quotientValue,U,W,eval_sub,eval_one,eval_pow,eval_X,← character_nat,norm_div]
  rw [geometricMean_congr clean,clear_denominator den U]
  apply geometricMean_congr; apply ae_of_all; intro x
  change polynomialSquare U x+polynomialSquare (C (s:ℂ)*W) x=s^2*polynomialSquare W x+polynomialSquare U x
  simp only [polynomialSquare,eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,mul_pow,add_comm]

private theorem lift {G : Diagram} (P : StripPresentation G) {s : ℝ} (sp : 0<s)
    {f g : Torus → ℝ} (fc : Continuous f) (gc : Continuous g) (fp : ∀ v,0 ≤ f v) (gp : ∀ v,0 ≤ g v)
    (floor : ∀ v,f v+g v ≤ squareMean P.n P.i P.j (rowSum P.rows v) (fourier 1 v) s) :
    geometricMean torusHaar f+geometricMean torusHaar g ≤ G.regularizedMahler (s^2) := by
  obtain ⟨H,fg,mean,fibres⟩ := chart_fibres P sp
  rw [← mean]
  exact circle_geometricMean_add_le fc.measurable gc.measurable (.of_forall fp) (.of_forall gp) fg
    (fibres.mono fun v eq => (floor v).trans_eq eq)

private theorem lift_strict {G : Diagram} (P : StripPresentation G) {s : ℝ} (sp : 0<s)
    {f g : Torus → ℝ} (fc : Continuous f) (gc : Continuous g) (fp : ∀ v,0 < f v) (gp : ∀ v,0 ≤ g v)
    (floor : ∀ v,f v+g v < squareMean P.n P.i P.j (rowSum P.rows v) (fourier 1 v) s) :
    geometricMean torusHaar f+geometricMean torusHaar g < G.regularizedMahler (s^2) := by
  obtain ⟨H,hg,mean,fibres⟩ := chart_fibres P sp
  have pos v := add_pos_of_pos_of_nonneg (fp v) (gp v)
  have sum : finiteLog torusHaar (fun v => f v+g v) := good (fc.add gc) pos
  apply lt_of_le_of_lt (add_mean fc gc (fun v => (fp v).le) gp pos)
  rw [← mean,geometricMean,if_pos sum,geometricMean,if_pos hg,exp_lt_exp]
  have strict := fibres.mono fun v eq => log_lt_log (pos v) ((floor v).trans_eq eq)
  have le := strict.mono fun _ h => h.le
  apply lt_of_le_of_ne (integral_mono_ae sum.2 hg.2 le)
  intro eq
  obtain ⟨v,lt,ev⟩ := (strict.and ((integral_eq_iff_of_ae_le sum.2 hg.2 le).mp eq)).exists
  exact lt.ne ev

private def ind (i k : ℕ) : ℤ := if i=k then 1 else 0

private theorem coeff_eq (i j k : ℕ) (w : ℂ) : rayCoeff i j k w=(ind i k:ℂ)-(ind j k:ℂ)*w := by
  by_cases a : i=k <;> by_cases b : j=k <;> simp [rayCoeff,ind,a,b]

theorem boundary_mean {G : Diagram} (P : StripPresentation G)
    (border : P.i=0 ∨ P.i=P.n ∨ P.j=0 ∨ P.j=P.n) {s : ℝ} (sp : 0<s) :
    1+(s+1/2)^2 ≤ G.regularizedMahler (s^2) := by
  let a := ind P.i 0+ind P.i P.n
  let b := -(ind P.j 0+ind P.j P.n)
  let c : ℂ := ((ind P.i 0:ℂ)-ind P.i P.n)/2
  let d : ℂ := ((ind P.j P.n:ℂ)-ind P.j 0)/2
  let F (v : Torus) := ‖rowSum P.rows v+c+d*fourier 1 v‖^2
  let h (v : Torus) := ‖(a:ℂ)+b*fourier 1 v‖
  let K (v : Torus) := s+h v/2
  have fc : Continuous F := (((row_continuous _).add continuous_const).add (continuous_const.mul (fourier 1).continuous)).norm.pow 2
  have hc : Continuous h := by dsimp [h]; fun_prop
  have kp (v : Torus) : 0<K v := add_pos_of_pos_of_nonneg sp (div_nonneg (norm_nonneg _) (by norm_num))
  have kc : Continuous K := continuous_const.add (hc.div_const 2)
  have unit : a=1 ∨ a= -1 ∨ b=1 ∨ b= -1 := by
    have np := P.pos.ne'
    rcases border with e|e|e|e <;> simp [a,b,ind,e,np,Ne.symm np]
  have hg := (unit_pencil a b unit).2
  change 1 ≤ geometricMean torusHaar (fun v => h v^2) at hg
  rw [geometricMean_square (.of_forall fun _ => norm_nonneg _)] at hg
  have hp : 1 ≤ geometricMean torusHaar h := by
    have nn := circle_geometricMean_nonneg h; nlinarith only [hg,nn]
  have hK : s+1/2 ≤ geometricMean torusHaar K := by
    have add := add_mean (f := fun _ : Torus => s) (g := fun v => (1/2:ℝ)*h v) continuous_const (continuous_const.mul hc)
      (fun _ => sp.le) (fun _ => mul_nonneg (by norm_num) (norm_nonneg _)) (fun v => add_pos_of_pos_of_nonneg sp (by dsimp [h]; positivity))
    rw [geometricMean_const s sp.le,geometricMean_scale (by norm_num : (0:ℝ) ≤ 1/2)] at add
    have eq : K=(fun v => s+1/2*h v) := by funext v; dsimp only [K]; ring
    rw [eq]; linarith only [hp,add]
  have k2 := pow_le_pow_left₀ (by positivity : 0 ≤ s+1/2) hK 2
  rw [← geometricMean_square (f := K) (.of_forall fun v => (kp v).le)] at k2
  apply (add_le_add (row_mean P.rows P.nonempty P.off c d).2 k2).trans
  apply lift P sp fc (kc.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  intro v
  have l := boundary_lower P.pos P.left_le P.right_le (rowSum P.rows v) (fourier 1 v) sp
  simp only [coeff_eq] at l
  have plus : (ind P.i 0:ℂ)-ind P.j 0*fourier 1 v+(ind P.i P.n-ind P.j P.n*fourier 1 v)=(a:ℂ)+b*fourier 1 v := by dsimp [a,b]; push_cast; ring
  have diff : rowSum P.rows v+(((ind P.i 0:ℂ)-ind P.j 0*fourier 1 v)-(ind P.i P.n-ind P.j P.n*fourier 1 v))/2=
      rowSum P.rows v+c+d*fourier 1 v := by dsimp [c,d]; ring
  rw [plus,diff,add_comm ((s+_ /2)^2)] at l; exact l

private theorem interior_mean {G : Diagram} (P : StripPresentation G)
    (ip : 0<P.i) (jp : 0<P.j) (il : P.i<P.n) (jl : P.j<P.n) {s : ℝ} (sp : 0<s) :
    1+s^2+s+s^2/(2*(1+s^2)) < G.regularizedMahler (s^2) := by
  have ne : P.i ≠ P.j := fun e => by have n := P.coincident e; omega
  let t := s^2
  let D (v : Torus) := t+‖rowSum P.rows v‖^2
  let b := geometricMean torusHaar D
  have tp : 0<t := sq_pos_of_pos sp
  have dc : Continuous D := continuous_const.add ((row_continuous _).norm.pow 2)
  have dp (v : Torus) : 0<D v := add_pos_of_pos_of_nonneg tp (sq_nonneg _)
  have mb : 1+t ≤ b := by
    have ge := (row_mean P.rows P.nonempty P.off 0 0).2
    simp only [add_zero,zero_mul] at ge
    have sum := add_mean (f := fun _ : Torus => t) (g := fun v => ‖rowSum P.rows v‖^2) continuous_const ((row_continuous _).norm.pow 2)
      (fun _ => tp.le) (fun _ => sq_nonneg _) dp
    rw [geometricMean_const t tp.le] at sum
    change _ ≤ b at sum; linarith only [ge,sum]
  have bp : 0<b := (by positivity : 0<1+t).trans_le mb
  have first := add_mean dc (g := fun _ : Torus => s) continuous_const (fun v => (dp v).le) (fun _ => sp.le) (fun v => add_pos (dp v) sp)
  rw [geometricMean_const s sp.le] at first
  have ratio := ratio_circle_mean dc dp (div_pos tp (by norm_num : (0:ℝ)<2))
  have lo := lift_strict P sp (dc.add continuous_const) (continuous_const.div dc (fun v => (dp v).ne'))
    (fun v => add_pos (dp v) sp) (fun v => div_nonneg (by positivity : 0 ≤ t/2) (dp v).le)
    (fun v => by
      have h := interior_lower ip jp il jl ne (rowSum P.rows v) (fourier 1 v) (norm_character 1 v) sp
      change D v+s+(t/2)/D v < _; simpa only [D,t,div_div] using h)
  change _+geometricMean torusHaar (fun v => (t/2)/D v) < _ at lo
  rw [ratio] at lo
  have inc : 1+t+t/(2*(1+t)) ≤ b+t/(2*b) := by
    have nn : 0 ≤ 2*b*(1+t)-t := by nlinarith only [mb,tp.le,mul_nonneg bp.le tp.le]
    have h := mul_nonneg (sub_nonneg.mpr mb) nn
    field_simp; linarith only [h]
  change b+s ≤ _ at first; change _+t/2/b < _ at lo
  rw [div_div] at lo
  change (geometricMean torusHaar (fun v => D v+s))+t/(2*b) < G.regularizedMahler (s^2) at lo
  change 1+t+s+t/(2*(1+t)) < _; linarith only [inc,lo,first]

/-- Interior ray terms force two distinct extra rows in the supporting strip. -/
theorem multi_mean {G : Diagram} (P : StripPresentation G)
    (ip : 0<P.i) (jp : 0<P.j) (il : P.i<P.n) (jl : P.j<P.n) (many : 1<P.rows.card) {s : ℝ} (sp : 0<s) :
    1+2*s+s^2/2 ≤ G.regularizedMahler (s^2) := by
  let D (v : Torus) := s^2+‖rowSum P.rows v‖^2
  have dc : Continuous D := continuous_const.add ((row_continuous _).norm.pow 2)
  have dp (v : Torus) : 0<D v := add_pos_of_pos_of_nonneg (sq_pos_of_pos sp) (sq_nonneg _)
  have ne : P.i ≠ P.j := fun e => by have := P.coincident e; omega
  have lo := lift P sp dc (g := fun _ => s) continuous_const (fun v => (dp v).le) (fun _ => sp.le)
    (fun v => by
      have h := interior_lower ip jp il jl ne (rowSum P.rows v) (fourier 1 v) (norm_character 1 v) sp
      change D v+s+s^2/(2*D v) < _ at h
      exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (dp v).le))).trans h.le)
  rw [geometricMean_const s sp.le] at lo
  have row : 1+s+s^2/2 ≤ geometricMean torusHaar D := row_two _ many sp
  linarith only [row,lo]

end Strip

/-- The two scales required from Lemma 4.16 for the remaining diagrams. -/
theorem Diagram.nonwide_auxiliary_scales (G : Diagram) (nw : ¬G.Wide) (ni : ¬G.IsInterval) :
    1.85 < G.regularizedMahler (1/4) ∧ 3.2 < G.regularizedMahler 1 := by
  obtain ⟨P⟩ := G.strip_presentation nw ni
  by_cases border : P.i=0 ∨ P.i=P.n ∨ P.j=0 ∨ P.j=P.n
  · have a := Strip.boundary_mean P border (by norm_num : (0:ℝ)<1/2)
    have b := Strip.boundary_mean P border zero_lt_one
    norm_num at a b; exact ⟨by linarith only [a],by linarith only [b]⟩
  · push Not at border
    have ip := Nat.pos_of_ne_zero border.1
    have jp := Nat.pos_of_ne_zero border.2.2.1
    have il := lt_of_le_of_ne P.left_le border.2.1
    have jl := lt_of_le_of_ne P.right_le border.2.2.2
    have a := Strip.interior_mean P ip jp il jl (by norm_num : (0:ℝ)<1/2)
    have b := Strip.interior_mean P ip jp il jl zero_lt_one
    norm_num at a b; exact ⟨by linarith only [a],by linarith only [b]⟩

end Littlewood.Diagrams
