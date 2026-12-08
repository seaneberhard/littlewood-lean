module

public import Littlewood.DiagramEnergy
public import Littlewood.ModulusProjection

@[expose] public section

/-! A direct sufficient condition for strict positivity in Proposition 4.9.
The supporting functional of the modulus at Ψ is a product of two
one-dimensional phases. Its pairing with every defect is explicit. -/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus Set
open scoped Classical ComplexConjugate
namespace Littlewood.Diagrams

private def chordPhase (x : Torus) : ℂ := conj (normPhase (1-fourier 1 x))

private theorem chordPhase_coe {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    chordPhase (x:Torus) = -Complex.I*Complex.exp ((π*x:ℝ)*Complex.I) := by
  let a := π*x
  have pos : 0<sin a := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (by dsimp [a]; nlinarith only [mul_lt_mul_of_pos_left hx.2 pi_pos])
  let u := Complex.exp ((a:ℂ)*Complex.I)
  have unit : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I _
  have wave : fourier 1 (x:Torus)=u*u := by
    rw [fourier_coe_apply]; dsimp only [u]; rw [← Complex.exp_add]; congr 1; dsimp [a]; push_cast; ring
  have id : 1-fourier 1 (x:Torus)=(-Complex.I*u)*(2*(sin a:ℂ)) := by
    let v := Complex.exp (-(a:ℂ)*Complex.I)
    have inv : v*u=1 := by dsimp only [u,v]; rw [← Complex.exp_add]; ring_nf; simp
    rw [wave,Complex.ofReal_sin,Complex.sin]
    change 1-u*u = -Complex.I*u*(2*((v-u)*Complex.I/2))
    linear_combination -inv + u*(v-u)*Complex.I_mul_I
  have hh : ‖1-fourier 1 (x:Torus)‖=2*sin a := by
    rw [id,norm_mul,norm_mul,norm_neg,Complex.norm_I,unit,one_mul,one_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]; norm_num
  rw [chordPhase,normPhase,map_div₀,Complex.conj_conj,Complex.conj_ofReal,hh,id]
  change _ = -Complex.I*u
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'))

/-- Fourier moments of the phase of 1-e(x). These are real and can
have either sign. -/
private theorem phase_moment (k : ℤ) :
    (∫ x : Torus,chordPhase x*fourier k x ∂torusHaar) = ((2/(π*(2*(k:ℝ)+1)):ℝ):ℂ) := by
  let c : ℂ := (π:ℂ)*(2*(k:ℂ)+1)*Complex.I
  have odd : 2*k+1 ≠ 0 := by omega
  have oddR : 2*(k:ℝ)+1 ≠ 0 := by exact_mod_cast odd
  have cn : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) (by exact_mod_cast odd)) Complex.I_ne_zero
  have e : Complex.exp c = -1 := by
    rw [show c=(k:ℂ)*(2*π*Complex.I)+π*Complex.I by dsimp [c]; ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]
  have hm : (volume : Measure Torus)=torusHaar := by
    simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [← hm,← AddCircle.intervalIntegral_preimage 1 0,zero_add]
  have eq : (∫ x in (0:ℝ)..1,chordPhase (x:Torus)*fourier k (x:Torus)) =
      ∫ x in (0:ℝ)..1,-Complex.I*Complex.exp (c*x) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo; intro x hx
    dsimp only; rw [chordPhase_coe hx,fourier_coe_apply,mul_assoc,← Complex.exp_add]; congr 2; dsimp [c]; push_cast; ring
  rw [eq,intervalIntegral.integral_const_mul,integral_exp_mul_complex cn]
  simp only [Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,e]
  dsimp only [c]; push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ho : 2*(k:ℂ)+1 ≠ 0 := by exact_mod_cast odd
  field_simp [hp,ho,Complex.I_ne_zero]; ring

/-- Fourier moments of the chord length appearing in the weight in (4.4). -/
theorem chord_moment (k : ℤ) :
    (∫ x : Torus,(‖1-fourier 1 x‖:ℂ)*fourier k x ∂torusHaar)=((4/(π*(1-4*(k:ℝ)^2)):ℝ):ℂ) := by
  have polar (u : ℂ) : conj (normPhase u)*conj u=(‖u‖:ℂ) := by
    by_cases hu : u=0
    · simp [hu]
    rw [normPhase,map_div₀,Complex.conj_conj,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast; field_simp [norm_ne_zero_iff.mpr hu]; ring
  have pt (x : Torus) : (‖1-fourier 1 x‖:ℂ)*fourier k x=
      chordPhase x*fourier k x-chordPhase x*fourier (k-1) x := by
    rw [← polar,sub_eq_add_neg (a := k),fourier_add,fourier_neg,map_sub,map_one]
    dsimp [chordPhase]; ring
  have ci (k : ℤ) : Integrable (fun x : Torus => chordPhase x*fourier k x) torusHaar := by
    have d := (continuous_const.sub (fourier 1 (T := (1:ℝ))).continuous : Continuous (fun x : Torus => 1-fourier 1 x)).measurable
    have m : Measurable chordPhase := Complex.continuous_conj.measurable.comp ((Complex.continuous_conj.measurable.comp d).div (Complex.measurable_ofReal.comp d.norm))
    refine Integrable.mono' (integrable_const (1:ℝ)) (m.mul (fourier k).continuous.measurable).aestronglyMeasurable ?_
    exact .of_forall fun x => by simp only [norm_mul,norm_character,mul_one,chordPhase,Complex.norm_conj]; exact normPhase_le _
  simp_rw [pt]; rw [integral_sub (ci k) (ci (k-1)),phase_moment,phase_moment,← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  have a : 2*(k:ℝ)+1≠0 := by exact_mod_cast (by omega : 2*k+1≠0)
  have b : 2*((k:ℝ)-1)+1≠0 := by exact_mod_cast (by omega : 2*(k-1)+1≠0)
  have d : 1-4*(k:ℝ)^2 ≠ 0 := by
    rw [show 1-4*(k:ℝ)^2 = -(2*(k:ℝ)+1)*(2*((k:ℝ)-1)+1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr a) b
  push_cast; field_simp [pi_ne_zero,a,b,d]; ring

private theorem normPhase_div (a b : ℂ) : normPhase (a/b)=normPhase a*conj (normPhase b) := by
  by_cases hb : b=0
  · simp [hb,normPhase]
  by_cases ha : a=0
  · simp [ha,normPhase]
  have prod : b*conj b=(‖b‖:ℂ)^2 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; norm_cast
  simp only [normPhase,map_div₀,norm_div,Complex.ofReal_div,Complex.conj_conj,Complex.conj_ofReal]
  field_simp [(map_ne_zero (starRingEnd ℂ)).mpr hb,Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb),
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)]
  linear_combination -(conj a)*(‖a‖:ℂ)*prod

private theorem phase_pair (k m : ℤ) :
    (∫ x : UnitAddTorus Bool,normPhase (intervalModel x)*mFourier (exponent (k,m)) x ∂productHaar Bool) =
      ((4/(π^2*(2*(k:ℝ)+1)*(1-2*(m:ℝ))):ℝ):ℂ) := by
  let f (i : Bool) (y : Torus) := if i then conj (chordPhase y*fourier (-m) y) else chordPhase y*fourier k y
  have point (x : UnitAddTorus Bool) : normPhase (intervalModel x)*mFourier (exponent (k,m)) x =
      ∏ i : Bool,f i (x i) := by
    simp only [f,Fintype.prod_bool,Bool.false_eq_true,if_false,if_true,map_mul,
      mFourier,exponent,fourier_neg,Complex.conj_conj,chordPhase,intervalModel,normPhase_div]
    dsimp only [ContinuousMap.coe_mk]; ring
  simp_rw [point]
  letI : MeasureSpace Torus := ⟨torusHaar⟩
  letI : IsProbabilityMeasure (volume : Measure Torus) := inferInstanceAs (IsProbabilityMeasure torusHaar)
  have prod := integral_fintype_prod_eq_prod Bool (E := fun _ => Torus) f
  rw [Fintype.prod_bool] at prod
  apply prod.trans
  change (∫ x : Torus, f true x ∂torusHaar)*(∫ x : Torus, f false x ∂torusHaar) = _
  simp only [f,Bool.false_eq_true,if_false,if_true,integral_conj,phase_moment,Complex.conj_ofReal]
  push_cast; rw [div_mul_div_comm]; congr 1 <;> ring

def defectSign (p : ℤ × ℤ) : ℝ := if insideCore p.1 p.2 then -1 else 1

/-- A computable rational lower bound after multiplying energy by π²/4.
The numerator is the sign of the finite change relative to the interval. -/
theorem Diagram.tangent_bound (G : Diagram) :
    (4/π^2)*∑ p ∈ G.sites,defectSign p/((2*(p.1:ℝ)+1)*(1-2*(p.2:ℝ))) ≤ G.energy := by
  let u (x : UnitAddTorus Bool) := normPhase (intervalModel x)
  let term (p : ℤ × ℤ) (x : UnitAddTorus Bool) := (defectSign p:ℂ)*(u x*mFourier (exponent p) x)
  have mb : Measurable intervalModel := by unfold intervalModel; fun_prop
  have mu : Measurable u := (Complex.continuous_conj.measurable.comp mb).div (Complex.measurable_ofReal.comp mb.norm)
  have it (p) : Integrable (term p) (productHaar Bool) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by dsimp only [term]; apply Measurable.aestronglyMeasurable; fun_prop)
    apply ae_of_all; intro x
    simp only [term,norm_mul,show ‖mFourier (exponent p) x‖=1 by simp [mFourier,norm_prod,norm_character],
      mul_one,defectSign]; split <;> simpa [u] using normPhase_le (intervalModel x)
  have id (x) : u x*sitePolynomial G.sites x=∑ p ∈ G.sites,term p x := by
    simp only [sitePolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intro p _; dsimp [term,defectSign]; split <;> push_cast <;> ring
  have ir (p) : Integrable (fun x => (term p x).re) (productHaar Bool) := (it p).re
  have M := integral_mono (integrable_finsetSum G.sites (fun p _ => ir p)) G.integrable_excess
    (fun x => by change (∑ p ∈ G.sites,(term p x).re) ≤ _; rw [← Complex.re_sum,← id]; exact normPhase_lower ..)
  change (∫ x,∑ p ∈ G.sites,(term p x).re ∂productHaar Bool) ≤ G.energy at M
  rw [integral_finsetSum _ (fun p _ => ir p)] at M
  apply le_trans _ M; apply le_of_eq
  rw [mul_sum]; apply sum_congr rfl; rintro ⟨k,m⟩ _
  have rr : (∫ x,(term (k,m) x).re ∂productHaar Bool)=(∫ x,term (k,m) x ∂productHaar Bool).re := integral_re (it (k,m))
  rw [rr]
  dsimp only [term,u]; rw [integral_const_mul,phase_pair,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [div_mul_div_comm]; ring

/-- On these two regions every added monomial pairs positively with
the interval phase. The number of additions and their distances are arbitrary. -/
theorem Diagram.energy_pos_opposite_sites (G : Diagram) (hn : G.sites.Nonempty)
    (region : ∀ p ∈ G.sites,(0 ≤ p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 1 < p.2)) : 0 < G.energy := by
  apply lt_of_lt_of_le _ G.tangent_bound
  apply mul_pos (by positivity)
  apply sum_pos _ hn
  intro p hp
  have hc : ¬insideCore p.1 p.2 := by have h := region p hp; unfold insideCore; omega
  rw [defectSign,if_neg hc]
  apply div_pos zero_lt_one
  rcases region p hp with h|h
  · apply mul_pos <;> exact_mod_cast (by omega : _)
  · apply mul_pos_of_neg_of_neg <;> exact_mod_cast (by omega : _)

end Littlewood.Diagrams
