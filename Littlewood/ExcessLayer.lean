module

public import Littlewood.Scale
public import Littlewood.DiagramEnergy

@[expose] public section

/-! Absolute convergence of the layer representation (4.2). The two
functions may have infinite L¹ norm individually. Monotonicity in the
amplitude computes the inner integral of the absolute difference. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood

private theorem kernel_norm_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    kernel a t ≤ kernel b t := by
  apply log_le_log (by positivity : (0:ℝ)<1+(a/t)^2)
  apply add_le_add_right
  rw [div_pow,div_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (sq_nonneg t)

theorem kernel_difference_variation {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in Ioi (0:ℝ),‖kernel a t-kernel b t‖)=π*|a-b| := by
  rcases le_total a b with h|h
  · simp_rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (kernel_norm_mono ha h _)),neg_sub]
    rw [integral_sub (integrable_kernel b hb) (integrable_kernel a ha),integral_kernel _ hb,integral_kernel _ ha,
      abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · simp_rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (kernel_norm_mono hb h _))]
    rw [integral_sub (integrable_kernel a ha) (integrable_kernel b hb),integral_kernel _ ha,integral_kernel _ hb,
      abs_of_nonneg (sub_nonneg.mpr h)]; ring

set_option maxHeartbeats 800000 in
theorem integrated_kernel_difference {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (f g : α → ℂ) (hf : Measurable f) (hg : Measurable g)
    (difference : Integrable (fun x => ‖f x‖-‖g x‖) μ) :
    let H (x : α) (t : ℝ) := kernel ‖f x‖ t-kernel ‖g x‖ t
    Integrable (fun p : α × ℝ => H p.1 p.2) (μ.prod (volume.restrict (Ioi 0))) ∧
      (∫ t in Ioi (0:ℝ),∫ x,H x t ∂μ)=π*(∫ x,‖f x‖-‖g x‖ ∂μ) := by
  intro H
  have meas (h : α → ℂ) (mh : Measurable h) : Measurable (fun p : α × ℝ => kernel ‖h p.1‖ p.2) :=
    (measurable_const.add (((mh.comp measurable_fst).norm.div measurable_snd).pow_const 2)).log
  have whole : Integrable (fun p : α × ℝ => H p.1 p.2) (μ.prod (volume.restrict (Ioi 0))) := by
    have hmeas : Measurable (fun p : α × ℝ => H p.1 p.2) := (meas f hf).sub (meas g hg)
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro x
      exact (integrable_kernel ‖f x‖ (norm_nonneg _)).sub (integrable_kernel ‖g x‖ (norm_nonneg _))
    · have eq (x) : (∫ t in Ioi (0:ℝ),‖H x t‖)=π*|‖f x‖-‖g x‖| := kernel_difference_variation (norm_nonneg _) (norm_nonneg _)
      simp_rw [eq]; exact difference.abs.const_mul _
  refine ⟨whole,?_⟩
  rw [← integral_integral_swap (f := H) whole]
  have id (x) : (∫ t in Ioi (0:ℝ),H x t)=π*(‖f x‖-‖g x‖) := by
    rw [show (∫ t in Ioi (0:ℝ),H x t)=_ from integral_sub (integrable_kernel _ (norm_nonneg (f x))) (integrable_kernel _ (norm_nonneg (g x))),
      integral_kernel _ (norm_nonneg _),integral_kernel _ (norm_nonneg _),mul_sub]
  simp_rw [id]; exact integral_const_mul ..

namespace Diagrams

theorem Diagram.layer_energy (G : Diagram) :
    let H (z : UnitAddTorus Bool) (t : ℝ) := kernel ‖G.eval z‖ t-kernel ‖intervalModel z‖ t
    Integrable (fun p : UnitAddTorus Bool × ℝ => H p.1 p.2) ((productHaar Bool).prod (volume.restrict (Ioi 0))) ∧
      (∫ t in Ioi (0:ℝ),∫ z,H z t ∂productHaar Bool)=π*G.energy := by
  have mb : Measurable intervalModel := (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply true))).div
    (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply false)))
  exact integrated_kernel_difference _ _ (mb.add (sitePolynomial G.sites).continuous.measurable) mb G.integrable_excess

end Diagrams
end Littlewood
