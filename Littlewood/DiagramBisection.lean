module

public import Littlewood.DiagramMahler
public import Littlewood.DiagramParity
public import Littlewood.PairedLog
public import Littlewood.Scale

@[expose] public section

/-! The bisection estimate (4.8) for arbitrary diagrams. The quartic
term survives averaging by the arithmetic-geometric mean inequality. -/
noncomputable section
open MeasureTheory Real
namespace Littlewood.Diagrams

def Diagram.logLayer (G : Diagram) (t : ℝ) : ℝ :=
  ∫ x,kernel ‖G.eval x‖ t ∂productHaar Bool

def Diagram.sqMahler (G : Diagram) : ℝ :=
  exp (2*∫ x,log ‖G.eval x‖ ∂productHaar Bool)

theorem Diagram.one_le_sqMahler (G : Diagram) : 1 ≤ G.sqMahler :=
  one_le_exp (mul_nonneg (by norm_num) G.mahler_bound.2.2)

@[fun_prop] theorem Diagram.eval_measurable (G : Diagram) : Measurable G.eval := by
  apply Measurable.add _ (sitePolynomial G.sites).continuous.measurable
  unfold intervalModel; fun_prop

theorem Diagram.integrable_logLayer (G : Diagram) {t : ℝ} (ht : 0<t) :
    Integrable (fun x => kernel ‖G.eval x‖ t) (productHaar Bool) := by
  obtain ⟨nz,li,_⟩ := G.mahler_bound
  have m : Measurable fun x => kernel ‖G.eval x‖ t := by
    unfold kernel; fun_prop
  apply Integrable.mono' ((integrable_const (log 2)).add (((li.sub (integrable_const (log t))).const_mul 2).abs)) m.aestronglyMeasurable
  filter_upwards [nz] with x hx
  have pos := norm_pos_iff.mpr hx
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg ..)]
  change log (1+(‖G.eval x‖/t)^2) ≤ log 2+|2*(log ‖G.eval x‖-log t)|
  let u := 2*(log ‖G.eval x‖-log t)
  have hu : exp u=(‖G.eval x‖/t)^2 := by
    dsimp only [u]; rw [← log_div pos.ne' ht.ne',show 2*log (‖G.eval x‖/t)=log ((‖G.eval x‖/t)^2) by rw [log_pow]; norm_num,exp_log (by positivity)]
  have one : 1 ≤ exp |u| := one_le_exp (abs_nonneg _)
  have sqle := exp_le_exp.mpr (le_abs_self u)
  rw [hu] at sqle
  calc
    _ ≤ log (2*exp |u|) := log_le_log (by positivity) (by linarith only [one,sqle])
    _ = _ := by rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]

private theorem integral_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (m : MeasurePreserving f μ ν)
    {g : Y → ℝ} (h : Integrable g ν) : (∫ x,g (f x) ∂μ)=∫ y,g y ∂ν := by
  have e := integral_map m.measurable.aemeasurable (f := g) (by rw [m.map_eq]; exact h.aestronglyMeasurable)
  rw [m.map_eq] at e; exact e.symm

private theorem exp_log_mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : X → ℝ} (pos : ∀ᵐ x ∂μ,0<r x) (li : Integrable (fun x => log (r x)) μ) (ri : Integrable r μ) :
    exp (∫ x,log (r x) ∂μ) ≤ ∫ x,r x ∂μ := by
  let m := ∫ x,log (r x) ∂μ
  have h : (fun x => log (r x)-m+1) ≤ᵐ[μ] fun x => r x/exp m := by
    filter_upwards [pos] with x hx
    simpa only [exp_sub,exp_log hx] using add_one_le_exp (log (r x)-m)
  have M := integral_mono_ae ((li.sub (integrable_const m)).add (integrable_const 1)) (ri.div_const _) h
  change (∫ x, log (r x)-m+1 ∂μ) ≤ ∫ x,r x/exp m ∂μ at M
  rw [integral_add (f := fun x => log (r x)-m) (g := fun _ => 1) (li.sub (integrable_const m)) (integrable_const _),
    integral_sub li (integrable_const _),integral_div] at M
  simp only [integral_const,probReal_univ,one_smul,show (∫ x,log (r x) ∂μ)=m from rfl,sub_self,zero_add] at M
  simpa using (le_div_iff₀ (exp_pos m)).mp M

set_option maxHeartbeats 700000 in
/-- Equation (4.8) with the parent Mahler term written as
μ² / (2 t⁴ exp(2 L_G(t))). -/
theorem Diagram.bisection_at_scale (G : Diagram) {t : ℝ} (ht : 0<t) :
    ((G.part 0).logLayer (t/2)+(G.part 1).logLayer (t/2))/4 +
      (G.sqMahler/(t^2*exp (G.logLayer t)))^2/2 ≤ G.logLayer t := by
  let μ := productHaar Bool
  let shift (x : UnitAddTorus Bool) := x+halfShift
  have mp : MeasurePreserving shift μ μ := measurePreserving_add_right _ _
  let L (x : UnitAddTorus Bool) := kernel ‖G.eval x‖ t
  let C (i : ℤ) (x : UnitAddTorus Bool) := kernel ‖(G.part i).eval (doubleFirst x)‖ (t/2)
  let U (x : UnitAddTorus Bool) := ‖G.eval x‖^2/t^2
  let f (x : UnitAddTorus Bool) := U x/(1+U x)
  let r (x : UnitAddTorus Bool) := f x*f (shift x)
  have ui (x) : 0 ≤ U x := by dsimp [U]; positivity
  have fi (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp only [f]; exact ⟨div_nonneg (ui _) (by linarith only [ui x]),
      (div_le_one (by linarith only [ui x])).mpr (by linarith)⟩
  have ri : Integrable r μ := by
    have mf : Measurable f := by dsimp only [f,U]; fun_prop
    apply Integrable.mono' (integrable_const (1:ℝ)) (mf.mul (mf.comp mp.measurable)).aestronglyMeasurable
    apply ae_of_all; intro x
    change ‖f x*f (shift x)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (fi x).1 (fi _).1)]
    exact mul_le_one₀ (fi x).2 (fi _).1 (fi _).2
  have li : Integrable L μ := G.integrable_logLayer ht
  have ci (i) : Integrable (C i) μ := (doubleFirst_preserving.integrable_comp ((G.part i).integrable_logLayer (half_pos ht)).aestronglyMeasurable).mpr ((G.part i).integrable_logLayer (half_pos ht))
  have cs (i) : (∫ x,C i x ∂μ)=(G.part i).logLayer (t/2) := integral_pull doubleFirst_preserving ((G.part i).integrable_logLayer (half_pos ht))
  have reg := doubleFirst_regular
  have point : (fun x => (C 0 x+C 1 x)/2+r x) ≤ᵐ[μ] fun x => L x+L (shift x) := by
    filter_upwards [reg] with x hx
    let a := (G.part 0).eval (doubleFirst x)
    let b := fourier 1 (x false)*(G.part 1).eval (doubleFirst x)
    have plus : G.eval x=a+b := G.eval_bisection x hx
    have minus : G.eval (shift x)=a-b := by
      rw [G.eval_bisection (shift x) (by simpa [shift,double_shift] using hx)]
      dsimp only [shift]; rw [double_shift,shift_character]; dsimp [a,b]; ring
    have bn : ‖b‖=‖(G.part 1).eval (doubleFirst x)‖ := by dsimp only [b]; rw [norm_mul,norm_character,one_mul]
    have layer (s : ℝ) : kernel s (t/2)=log (1+4*(s^2/t^2)) := by unfold kernel; congr 1; ring
    have plain (s : ℝ) : kernel s t=log (1+s^2/t^2) := by rw [kernel,div_pow]
    dsimp only [L,C,r,f,U]; rw [plus,minus,layer,layer,plain,plain]
    simpa only [a,bn] using paired_log a b (sq_pos_of_pos ht)
  have M := integral_mono_ae (f := fun x => (C 0 x+C 1 x)/2+r x) (g := fun x => L x+L (shift x))
    (((ci 0).fun_add (ci 1)).div_const 2 |>.fun_add ri) (li.fun_add ((mp.integrable_comp li.aestronglyMeasurable).mpr li)) point
  change (∫ x,(C 0 x+C 1 x)/2+r x ∂μ) ≤ ∫ x,L x+L (shift x) ∂μ at M
  rw [integral_add (f := fun x => (C 0 x+C 1 x)/2) (((ci 0).fun_add (ci 1)).div_const 2) ri,integral_div,integral_add (ci 0) (ci 1),
    cs,cs,integral_add (g := fun x => L (shift x)) li ((mp.integrable_comp li.aestronglyMeasurable).mpr li),integral_pull (g := L) mp li] at M
  obtain ⟨nz,gi,_⟩ := G.mahler_bound
  have fp : ∀ᵐ x ∂μ,0<f x := nz.mono fun x hx =>
    div_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_pos_of_pos ht)) (by linarith only [ui x])
  have fid : (fun x => log (f x)) =ᵐ[μ] fun x => 2*log ‖G.eval x‖-log (t^2)-L x := by
    filter_upwards [nz] with x hx
    have hp := norm_pos_iff.mpr hx
    dsimp only [f,U,L,kernel]; rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_pow,div_pow]; norm_num
  have lf : Integrable (fun x => log (f x)) μ := (((gi.const_mul 2).sub (integrable_const (log (t^2)))).sub li).congr fid.symm
  have fs : (∫ x,log (f x) ∂μ)=2*(∫ x,log ‖G.eval x‖ ∂μ)-log (t^2)-G.logLayer t := by
    rw [integral_congr_ae fid,integral_sub (f := fun x => 2*log ‖G.eval x‖-log (t^2)) ((gi.const_mul 2).sub (integrable_const _)) li,
      integral_sub (f := fun x => 2*log ‖G.eval x‖) (g := fun _ => log (t^2)) (gi.const_mul 2) (integrable_const _),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]; rfl
  have logprod : (fun x => log (r x)) =ᵐ[μ] fun x => log (f x)+log (f (shift x)) := by
    filter_upwards [fp,mp.quasiMeasurePreserving.ae fp] with x h k using log_mul h.ne' k.ne'
  have av := exp_log_mean_le (r := r) ((fp.and (mp.quasiMeasurePreserving.ae fp)).mono fun _ h => mul_pos h.1 h.2)
      ((lf.add ((mp.integrable_comp lf.aestronglyMeasurable).mpr lf)).congr logprod.symm) ri
  rw [integral_congr_ae logprod,integral_add (g := fun x => log (f (shift x))) lf ((mp.integrable_comp lf.aestronglyMeasurable).mpr lf),integral_pull (g := fun x => log (f x)) mp lf,
    fs,exp_add,exp_sub,exp_sub,exp_log (sq_pos_of_pos ht)] at av
  change _ ≤ (∫ x,L x ∂μ)+(∫ x,L x ∂μ) at M
  change _ ≤ G.logLayer t+G.logLayer t at M
  rw [← div_mul_eq_div_div,← sq] at av
  change (G.sqMahler/(t^2*exp (G.logLayer t)))^2 ≤ _ at av
  linarith only [M,av]

end Littlewood.Diagrams
