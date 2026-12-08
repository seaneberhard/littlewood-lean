module

public import Littlewood.Scale

@[expose] public section

/-! The two distributional estimates in Proposition 2.3. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

private theorem kernel_le_square (a s : ℝ) : kernel a s ≤ (a / s)^2 := by
  have := log_le_sub_one_of_pos (by positivity : 0 < 1+(a/s)^2)
  unfold kernel; linarith

theorem integrable_kernel_slice {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℂ) (hm : Measurable f) (h₂ : Integrable (fun x => ‖f x‖^2) μ) (s : ℝ) :
    Integrable (fun x => kernel ‖f x‖ s) μ := by
  apply (h₂.div_const (s^2)).mono'
    ((measurable_const.add ((hm.norm.div_const _).pow_const 2)).log.aestronglyMeasurable)
  apply ae_of_all
  intro x
  change ‖kernel ‖f x‖ s‖ ≤ ‖f x‖ ^ 2 / s ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _), ← div_pow]
  exact kernel_le_square _ _

theorem superlevel_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℂ) (hm : Measurable f) (h₂ : Integrable (fun x => ‖f x‖^2) μ)
    {s : ℝ} (hs : 0 < s) :
    μ.real {x | s ≤ ‖f x‖} ≤ scaleMass μ f s / (s*log 2) := by
  let S := {x | s ≤ ‖f x‖}
  have hi := integrable_kernel_slice f hm h₂ s
  have hge : log 2 * μ.real S ≤ ∫ x in S, kernel ‖f x‖ s ∂μ := by
    apply setIntegral_ge_of_const_le_real (measurableSet_le measurable_const hm.norm)
      (measure_ne_top μ S) _ hi.integrableOn
    intro x hx
    have h : 1 ≤ ‖f x‖/s := (one_le_div hs).mpr hx
    exact log_le_log (by norm_num) (by nlinarith [sq_nonneg (‖f x‖/s-1)])
  have h := hge.trans (setIntegral_le_integral hi (ae_of_all _ (fun x => kernel_nonneg ‖f x‖ s)))
  apply (le_div_iff₀ (mul_pos hs (log_pos (by norm_num)))).mpr
  change μ.real S * _ ≤ s * _
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

private theorem small_square_le (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (has : a ≤ s) :
    a^2 ≤ (2*s^2)*kernel a s := by
  let u := (a/s)^2
  have hu : 0 ≤ u := sq_nonneg _
  have hu' : u ≤ 1 := by
    exact (sq_le_one_iff₀ (div_nonneg ha hs.le)).mpr ((div_le_one hs).mpr has)
  have hpos : 0 < 1+u := by linarith
  have hlog := one_sub_inv_le_log_of_pos hpos
  have hdiv : u/2 ≤ 1-(1+u)⁻¹ := by
    rw [show 1-(1+u)⁻¹ = u/(1+u) by field_simp; ring, le_div_iff₀ hpos]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have h := mul_le_mul_of_nonneg_right (hdiv.trans hlog) (sq_nonneg s)
  have he : u * s^2 = a^2 := by dsimp [u]; field_simp
  change a^2 ≤ 2*s^2*log (1+u)
  linarith

theorem sublevel_energy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℂ) (hm : Measurable f) (h₂ : Integrable (fun x => ‖f x‖^2) μ)
    {s : ℝ} (hs : 0 < s) :
    (∫ x in {x | ‖f x‖ < s}, ‖f x‖^2 ∂μ) ≤ 2*s*scaleMass μ f s := by
  let S := {x | ‖f x‖ < s}
  have hi := integrable_kernel_slice f hm h₂ s
  calc
    _ ≤ ∫ x in S, (2*s^2)*kernel ‖f x‖ s ∂μ := by
      apply setIntegral_mono_on h₂.integrableOn ((hi.const_mul _).integrableOn)
        (measurableSet_lt hm.norm measurable_const)
      intro x hx; exact small_square_le _ _ (norm_nonneg _) hs (le_of_lt hx)
    _ ≤ ∫ x, (2*s^2)*kernel ‖f x‖ s ∂μ :=
      setIntegral_le_integral (hi.const_mul _) (ae_of_all _ (fun x =>
        mul_nonneg (by positivity) (kernel_nonneg ‖f x‖ s)))
    _ = _ := by rw [integral_const_mul, scaleMass]; ring

end Littlewood
