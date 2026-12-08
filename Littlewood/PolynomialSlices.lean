module

public import Littlewood.PolynomialMahler

@[expose] public section

/-! Fubini step in the multivariate Jensen bound. A uniform upper bound
and the logarithmic mean of the leading coefficient control the full
absolute logarithm even near the zero set of a slice. -/
noncomputable section
open MeasureTheory Filter Real Set Polynomial
namespace Littlewood

theorem polynomial_slices {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    (F : Torus × Y → ℂ) (Q : Y → ℂ[X]) (g : Y → ℂ)
    (hm : Measurable F) {C : ℝ} (hc : 0 ≤ C) (cap : ∀ z,‖F z‖ ≤ C)
    (eq : ∀ x y,F (x,y)=(Q y).eval (fourier 1 x))
    (coeff : ∀ᵐ y ∂μ,(Q y).leadingCoeff=g y ∧ g y ≠ 0)
    (hi : Integrable (fun y => log ‖g y‖) μ) :
    (∀ᵐ z ∂torusHaar.prod μ,F z ≠ 0) ∧
    Integrable (fun z => log ‖F z‖) (torusHaar.prod μ) ∧
    (∫ y,log ‖g y‖ ∂μ) ≤ ∫ z,log ‖F z‖ ∂torusHaar.prod μ := by
  let L (z : Torus × Y) := log ‖F z‖
  have ml : Measurable L := measurable_log.comp hm.norm
  have fiber : ∀ᵐ y ∂μ,(∀ᵐ x ∂torusHaar,F (x,y) ≠ 0) ∧
      Integrable (fun x => L (x,y)) torusHaar ∧ log ‖g y‖ ≤ ∫ x,L (x,y) ∂torusHaar := by
    filter_upwards [coeff] with y h
    have nz := leadingCoeff_ne_zero.mp (h.1.trans_ne h.2)
    obtain ⟨z,i,_⟩ := polynomial_log_mean (Q y) nz
    have bound := (le_max_left ..).trans (extreme_coefficients_le_mahler (Q y) nz)
    dsimp only [L]; simp_rw [eq]
    exact ⟨z,i,(log_le_iff_le_exp (norm_pos_iff.mpr h.2)).mpr (h.1 ▸ bound)⟩
  have ms : MeasurableSet {z | F z ≠ 0} := (measurableSet_singleton (0:ℂ)).compl.preimage hm
  have nz : ∀ᵐ z ∂torusHaar.prod μ,F z ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae ms).mpr ((Measure.ae_ae_comm (p := fun x y => F (x,y) ≠ 0) ms).mpr (fiber.mono fun _ h => h.1))
  have inner : (fun y => ∫ x,‖L (x,y)‖ ∂torusHaar) ≤ᵐ[μ] fun y => 2*C-log ‖g y‖ := by
    filter_upwards [fiber] with y h
    have b (x) : ‖L (x,y)‖ ≤ 2*C-L (x,y) := by
      rw [Real.norm_eq_abs,abs_le]
      have le : L (x,y) ≤ C := (log_le_self (norm_nonneg _)).trans (cap _)
      constructor <;> linarith only [le,hc]
    have ineq := integral_mono h.2.1.norm ((integrable_const (2*C)).sub h.2.1) b
    change (∫ x,‖L (x,y)‖ ∂torusHaar) ≤ (∫ x,2*C-L (x,y) ∂torusHaar) at ineq
    rw [integral_sub (integrable_const _) h.2.1,integral_const,probReal_univ,one_smul] at ineq
    exact ineq.trans (sub_le_sub_left h.2.2 _)
  have all : Integrable L (torusHaar.prod μ) := by
    apply (integrable_prod_iff' ml.aestronglyMeasurable).mpr
    refine ⟨fiber.mono (fun _ h => h.2.1),?_⟩
    apply integrable_of_le_of_le ml.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun y => integral_nonneg (fun x => norm_nonneg (L (x,y)))) inner (integrable_const 0) ((integrable_const (2*C)).sub hi)
  refine ⟨nz,all,?_⟩
  rw [show (∫ z,log ‖F z‖ ∂torusHaar.prod μ)=_ from integral_prod_symm L all]
  exact integral_mono_ae hi all.integral_prod_right (fiber.mono fun _ h => h.2.2)

end Littlewood
