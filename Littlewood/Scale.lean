module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Proposition 2.3(a). Integration of the logarithmic kernel recovers
the L¹ norm. The proof works on any sigma-finite measure space. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace Littlewood

def kernel (a s : ℝ) : ℝ := log (1 + (a / s)^2)

theorem kernel_nonneg (a s : ℝ) : 0 ≤ kernel a s :=
  log_nonneg (by nlinarith [sq_nonneg (a/s)])

private def primitive (x : ℝ) : ℝ :=
  x * log (1 + x^2) - 2 * (x * log x) + 2 * arctan x

private theorem primitive_cont : Continuous primitive := by
  unfold primitive
  exact ((continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).log
    (fun x => by change 1 + x^2 ≠ 0; positivity))).sub (continuous_const.mul continuous_mul_log)).add
    (continuous_const.mul continuous_arctan)

private theorem kernel_one_eq {x : ℝ} (hx : 0 < x) :
    kernel 1 x = log (1+x^2) - 2 * log x := by
  unfold kernel
  have he : 1 + (1 / x)^2 = (1 + x^2)/x^2 := by field_simp; ring
  rw [he, log_div (by positivity) (by positivity), log_pow]
  norm_num

private theorem primitive_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt primitive (kernel 1 x) x := by
  have h₁ := (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).const_add 1 |>.log
    (by dsimp; positivity))
  have h₂ := ((hasDerivAt_id x).mul (hasDerivAt_log hx.ne')).const_mul 2
  have h₃ := (hasDerivAt_arctan x).const_mul 2
  convert (h₁.sub h₂).add h₃ using 1
  · rfl
  rw [kernel_one_eq hx]
  dsimp
  field_simp
  ring

private theorem primitive_limit : Tendsto primitive atTop (𝓝 π) := by
  have hzero : Tendsto (fun x : ℝ => x * kernel 1 x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact mul_nonneg hx.le (kernel_nonneg _ _)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + (1/x)^2)
      calc
        x * kernel 1 x ≤ x * ((1/x)^2) := by
          apply mul_le_mul_of_nonneg_left _ hx.le
          unfold kernel; linarith
        _ = x⁻¹ := by field_simp
  have har := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have h := hzero.add ((tendsto_const_nhds (x := (2:ℝ))).mul har)
  convert h.congr' _ using 1
  · congr 1; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [primitive]
    rw [kernel_one_eq hx]
    ring

theorem integral_kernel (a : ℝ) (ha : 0 ≤ a) :
    ∫ s in Ioi (0:ℝ), kernel a s = π * a := by
  have hunit := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (g' := kernel 1) primitive_cont.continuousWithinAt
    primitive_deriv (fun x _ => kernel_nonneg 1 x) primitive_limit
  have h1 : ∫ s in Ioi (0:ℝ), kernel 1 s = π := by simpa [primitive] using hunit
  rcases ha.eq_or_lt with rfl | hapos
  · simp [kernel]
  have h := integral_comp_mul_left_Ioi (kernel 1) 0 (inv_pos.mpr hapos)
  have e : (fun s => kernel 1 (a⁻¹ * s)) = kernel a := by
    funext s
    simp [kernel, div_eq_mul_inv, mul_comm]
  rw [e, mul_zero, h1] at h
  simpa [smul_eq_mul, mul_comm] using h

theorem integrable_kernel (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (kernel a) (Ioi (0:ℝ)) := by
  rcases ha.eq_or_lt with rfl | ha
  · have h : kernel 0 = fun _ => 0 := by funext x; simp [kernel]
    rw [h]
    exact integrable_zero _ _ _
  apply Integrable.of_integral_ne_zero
  rw [integral_kernel _ ha.le]
  positivity

/-- The normalization in Definition 2.1 with a general base measure. -/
def scaleMass {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) (s : ℝ) : ℝ :=
  s * ∫ x, kernel ‖f x‖ s ∂μ

theorem integrable_kernel_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (f : α → ℂ) (hm : Measurable f) (hi : Integrable f μ) :
    Integrable (fun p : α × ℝ => kernel ‖f p.1‖ p.2)
      (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F : α × ℝ → ℝ := fun p => kernel ‖f p.1‖ p.2
  have hmeas : Measurable F := by
    exact (measurable_const.add (((hm.comp measurable_fst).norm.div measurable_snd).pow_const 2)).log
  change Integrable F (μ.prod ν)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro x
    exact integrable_kernel ‖f x‖ (norm_nonneg (f x))
  · have he (x : α) : (∫ s, ‖F (x,s)‖ ∂ν) = π * ‖f x‖ := by
      simp only [F, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _)]
      exact integral_kernel _ (norm_nonneg _)
    simp_rw [he]
    exact hi.norm.const_mul π

set_option maxHeartbeats 800000 in
theorem integral_scaleMass {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (f : α → ℂ) (hm : Measurable f) (hi : Integrable f μ) :
    ∫ s in Ioi (0:ℝ), scaleMass μ f s / s = π * ∫ x, ‖f x‖ ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F : α × ℝ → ℝ := fun p => kernel ‖f p.1‖ p.2
  have hint : Integrable F (μ.prod ν) := integrable_kernel_prod f hm hi
  calc
    _ = ∫ s, ∫ x, kernel ‖f x‖ s ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      unfold scaleMass
      exact mul_div_cancel_left₀ _ (ne_of_gt hs)
    _ = ∫ x, ∫ s, kernel ‖f x‖ s ∂ν ∂μ := (integral_integral_swap hint).symm
    _ = _ := by simp only [ν, integral_kernel _ (norm_nonneg _), integral_const_mul]

end Littlewood
