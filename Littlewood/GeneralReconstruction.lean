module

public import Littlewood.InverseTheorem

@[expose] public section

/-! The general L²-input reconstruction theorem. An L² perturbation
of energy t/ν costs at most two units in the local logarithmic average
once the unperturbed scale density is allowed a factor of two. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

def circleDensity (f : Torus → ℂ) (s : ℝ) := ∫ x,kernel ‖f x‖ s ∂torusHaar

private theorem perturbed_kernel (a b : ℂ) {s : ℝ} (hs : 0 < s) :
    kernel ‖a‖ s ≤ 2*kernel ‖b‖ s+2*‖a-b‖^2/s^2 := by
  let x := ‖b‖/s
  let d := ‖a-b‖/s
  have hx : 0 ≤ x := div_nonneg (norm_nonneg _) hs.le
  have hd : 0 ≤ d := div_nonneg (norm_nonneg _) hs.le
  have tri : ‖a‖/s ≤ x+d := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hs.le
    simpa only [add_sub_cancel] using norm_add_le b (a-b)
  have sq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hs.le) tri 2
  have p : 1+(‖a‖/s)^2 ≤ (1+x^2)^2*(1+2*d^2) := by
    nlinarith only [sq,sq_nonneg (x-d),sq_nonneg (x^2),mul_nonneg (sq_nonneg x) (sq_nonneg d),mul_nonneg (sq_nonneg (x^2)) (sq_nonneg d)]
  have bound := log_le_log (by positivity : 0 < 1+(‖a‖/s)^2) p
  rw [log_mul (by positivity) (by positivity),log_pow] at bound
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1+2*d^2)
  change log (1+(‖a‖/s)^2) ≤ 2*log (1+x^2)+_
  have e : d^2=‖a-b‖^2/s^2 := div_pow .. 
  rw [show 2*‖a-b‖^2/s^2=2*d^2 by rw [e]; ring]
  push_cast at bound; linarith only [bound,h]

theorem density_perturbation (A : Finset ℤ) (f : Torus → ℂ) (hf : MemLp f 2 torusHaar)
    (hm : Measurable f) {s : ℝ} (hs : 0<s) :
    density A s ≤ 2*circleDensity f s+(2/s^2)*(∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) := by
  have hA := cm_l2 (positiveSum A)
  have h₁ := integrable_kernel_slice _ (positiveSum A).continuous.measurable (hA.integrable_norm_pow (p := 2) (by decide)) s
  have h₂ := integrable_kernel_slice _ hm (hf.integrable_norm_pow (p := 2) (by decide)) s
  have he : Integrable (fun x => ‖positiveSum A x-f x‖^2) torusHaar := (hA.sub hf).integrable_norm_pow (p := 2) (by decide)
  rw [← density_circle,circleDensity,← integral_const_mul,← integral_const_mul,← integral_add (h₂.const_mul _) (he.const_mul _)]
  apply integral_mono h₁ ((h₂.const_mul _).add (he.const_mul _))
  intro x; apply (perturbed_kernel (positiveSum A x) (f x) hs).trans_eq
  change 2*kernel ‖f x‖ s+2*‖positiveSum A x-f x‖^2/s^2=2*kernel ‖f x‖ s+(2/s^2)*‖positiveSum A x-f x‖^2
  ring

def GeneralReconstruction : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ ν : ℕ, 2 ≤ ν ∧ ∀ (A : Finset ℤ) (f : Torus → ℂ) (t : ℝ),
    A.Nonempty → MemLp f 2 torusHaar → (ν:ℝ) ≤ t →
    (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t/ν →
    (∀ x y : ℝ, t/ν ≤ x → x < t → t < y → y ≤ ν*t →
      (∫ s in Icc x y,circleDensity f s) ≤ B*(log y-log x)) →
    ∃ P : ProgressionSum, admissible A.card ν P ∧ (errorEnergy A P:ℝ) ≤ ν*t

private theorem circleDensity_congr {f g : Torus → ℂ} (he : f =ᵐ[torusHaar] g) :
    circleDensity f=circleDensity g := by
  funext s; unfold circleDensity
  exact integral_congr_ae (he.mono fun _ e => by simp only [e])

set_option maxHeartbeats 500000 in
private theorem density_window_transfer (A : Finset ℤ) (g : Torus → ℂ) (hg : MemLp g 2 torusHaar)
    (hm : Measurable g) {x y B : ℝ} (hx₀ : 0<x) (hxy : x<y)
    (error : (∫ u,‖positiveSum A u-g u‖^2 ∂torusHaar) ≤ x)
    (localFit : (∫ s in Icc x y,circleDensity g s) ≤ B*(log y-log x)) :
    (∫ s in Icc x y,density A s) ≤ (2*B+2)*(log y-log x) := by
  have hsub : Icc x y ⊆ Ioi (0:ℝ) := fun _ hs => hx₀.trans_le hs.1
  have hall := (integrable_kernel_prod (μ := torusHaar) g hm (hg.integrable (by norm_num))).integral_prod_right
  have hi : IntegrableOn (circleDensity g) (Icc x y) volume :=
    IntegrableOn.mono_set (μ := volume) (s := Icc x y) (t := Ioi 0) (f := circleDensity g) hall hsub
  have invI : IntegrableOn (fun s : ℝ => s⁻¹) (Icc x y) :=
    (continuousOn_id.inv₀ (fun s (hs : s ∈ Icc x y) => (hx₀.trans_le hs.1).ne')).integrableOn_Icc
  have point (s : ℝ) (hs : s ∈ Icc x y) : density A s ≤ 2*circleDensity g s+2*s⁻¹ := by
    have hp := hx₀.trans_le hs.1
    apply (density_perturbation A g hg hm hp).trans; apply add_le_add_right
    exact (mul_le_mul_of_nonneg_left (error.trans hs.1) (by positivity : 0 ≤ 2/s^2)).trans_eq
      (by field_simp)
  have dI : IntegrableOn (density A) (Icc x y) :=
    IntegrableOn.mono_set (μ := volume) (s := Icc x y) (t := Ioi 0) (f := density A) (density_integrable A) hsub
  have h := setIntegral_mono_on (μ := volume) (s := Icc x y) (f := density A)
    (g := fun s => 2*circleDensity g s+2*s⁻¹) dI ((hi.const_mul 2).add (invI.const_mul 2)) measurableSet_Icc point
  rw [integral_add (hi.const_mul 2) (invI.const_mul 2),integral_const_mul,integral_const_mul] at h
  have ilog : (∫ s in Icc x y,s⁻¹)=log y-log x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy.le,integral_inv,log_div (hx₀.trans hxy).ne' hx₀.ne']
    rw [uIcc_of_le hxy.le]; exact fun hh => (not_le_of_gt hx₀) hh.1
  rw [ilog] at h
  linarith only [h,localFit]

/-- Theorem 3.1 for an arbitrary L² function on the circle. -/
theorem generalReconstruction_of_primeGreenRuzsa (gr : PrimeGreenRuzsa) : GeneralReconstruction := by
  intro B hB
  obtain ⟨ν,hν,rec⟩ := reconstruction_of_greenRuzsa gr (2*B+2) (by linarith)
  refine ⟨ν,hν,?_⟩
  intro A f t hA hf ht herr hloc
  apply rec A t hA ht
  intro x y hx hxt hty hy
  have hν₀ : (0:ℝ)<ν := by exact_mod_cast (by omega : 0 < ν)
  have hx₀ := (div_pos (hν₀.trans_le ht) hν₀).trans_le hx
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[torusHaar] g := hf.aestronglyMeasurable.ae_eq_mk
  apply density_window_transfer A g (hf.ae_eq he) hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable hx₀ (hxt.trans hty)
  · have ee : (∫ u,‖positiveSum A u-g u‖^2 ∂torusHaar)=(∫ u,‖positiveSum A u-f u‖^2 ∂torusHaar) :=
      integral_congr_ae (he.symm.mono fun _ e => by simp only [e])
    exact ee.le.trans (herr.trans hx)
  · rw [circleDensity_congr he.symm]
    exact hloc x y hx hxt hty hy

end Littlewood
