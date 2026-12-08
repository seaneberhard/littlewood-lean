module

public import Littlewood.ShiftVariance

@[expose] public section

/-! The random-modulation quadratic form and the expected mixed fourth
moment in Lemma 3.12. All bounds refer to the actual Fourier coefficients. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace Littlewood

theorem shift_pairing_bound {S V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V)
    (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {φ ψ : Torus → ℂ} (hφ : AEStronglyMeasurable φ torusHaar) (hψ : MemLp ψ 2 torusHaar)
    (hs : Function.support φ ⊆ S) {L δ : ℝ} (hL : ∀ y, ‖φ y‖ ≤ L)
    (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ) :
    (∫ h, ‖∫ y, ⟪fourier h y*φ y,ψ y⟫_ℂ ∂torusHaar‖^2 ∂p.toMeasure) ≤
      (δ*L^2) * ∫ y in S, ‖ψ y‖^2 ∂torusHaar := by
  let a (y : Torus) := conj (φ y)*ψ y
  have hm : AEStronglyMeasurable a torusHaar :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hφ).mul hψ.aestronglyMeasurable
  have hnorm (y : Torus) : ‖a y‖ ≤ L*‖ψ y‖ := by
    simpa [a,norm_mul] using mul_le_mul_of_nonneg_right (hL y) (norm_nonneg (ψ y))
  have ha : MemLp a 2 torusHaar := hψ.of_le_mul hm (ae_of_all _ hnorm)
  have hzero (y : Torus) (hy : y ∉ S) : a y = 0 := by
    have hz : φ y = 0 := not_ne_iff.mp fun h => hy (hs h)
    simp [a,hz]
  have hsa : Function.support a ⊆ S := by intro y hy; by_contra hh; exact hy (hzero _ hh)
  have he (h : ℤ) : (∫ y, ⟪fourier h y*φ y,ψ y⟫_ℂ ∂torusHaar) = fourierCoeff a h := by
    apply integral_congr_ae; apply ae_of_all; intro y
    change ⟪fourier h y*φ y,ψ y⟫_ℂ = fourier (-h) y*a y
    rw [RCLike.inner_apply,fourier_neg,map_mul]; dsimp [a]; ring
  have hδ₀ := measureReal_nonneg.trans (hδ 0)
  simp_rw [he]
  apply (shift_variance_bound hV hv p hp ha hsa hδ).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hδ₀
  rw [← integral_const_mul,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) (f := fun y => ‖a y‖^2) (fun y hy => by simp [hzero y hy])]
  apply integral_mono (ha.integrable_norm_pow (p := 2) (by decide)).integrableOn
    ((hψ.integrable_norm_pow (p := 2) (by decide)).const_mul (L^2)).integrableOn
  intro y; exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm y) 2).trans_eq (mul_pow ..)

theorem expected_shifted_coeff {S V : Set Torus} (hV : MeasurableSet V)
    (hv : 0 < torusHaar.real V) (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {φ : Torus → ℂ} (hφ : AEStronglyMeasurable φ torusHaar)
    (hs : Function.support φ ⊆ S) {L δ : ℝ} (hL : ∀ y, ‖φ y‖ ≤ L)
    (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ) (n : ℤ) :
    (∫ h, ‖fourierCoeff φ (n-h)‖^2 ∂p.toMeasure) ≤ (δ*L^2)*torusHaar.real S := by
  have hχ : MemLp (fun y : Torus => fourier n y) 2 torusHaar := cm_l2 (fourier n)
  have H := shift_pairing_bound hV hv p hp hφ hχ hs hL hδ
  have he (h : ℤ) : (∫ y : Torus, ⟪fourier h y*φ y,fourier n y⟫_ℂ ∂torusHaar) =
      conj (fourierCoeff φ (n-h)) := by
    rw [← coeff_modulate φ h n]
    change _ = conj (∫ y, fourier (-n) y*(fourier h y*φ y) ∂torusHaar)
    rw [← integral_conj]; apply integral_congr_ae; apply ae_of_all; intro y
    simp only [RCLike.inner_apply,fourier_neg,map_mul,starRingEnd_self_apply]
  simpa only [he,Complex.norm_conj,norm_character,one_pow,integral_const,Measure.real,Measure.restrict_apply_univ,
    smul_eq_mul,mul_one] using H

/-- Test the shifted Fourier coefficients against an arbitrary summable
nonnegative weight. A fixed second class contributes its squared spectrum. -/
theorem expected_mixed_shift {S V : Set Torus} (hV : MeasurableSet V)
    (hv : 0 < torusHaar.real V) (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {φ : Torus → ℂ} (hφ : AEStronglyMeasurable φ torusHaar)
    (hs : Function.support φ ⊆ S) {L δ : ℝ} (hL : ∀ y, ‖φ y‖ ≤ L)
    (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ)
    {w : ℤ → ℝ} (hw₀ : ∀ n, 0 ≤ w n) (hw : Summable w) :
    (∫ h, ∑' n : ℤ, ‖fourierCoeff φ (n-h)‖^2*w n ∂p.toMeasure) ≤
      (δ*L^2*torusHaar.real S) * ∑' n, w n := by
  let C := δ*L^2*torusHaar.real S
  let Z (n h : ℤ) := ‖fourierCoeff φ (n-h)‖^2*w n
  have hpos (n h) : 0 ≤ Z n h := mul_nonneg (sq_nonneg _) (hw₀ _)
  have hi (n) : Integrable (fun h : ℤ => ‖fourierCoeff φ (n-h)‖^2) p.toMeasure := by
    apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable
      ((∫ y, ‖φ y‖ ∂torusHaar)^2) ?_).integrable le_rfl
    apply ae_of_all; intro h
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖fourierCoeff φ (n-h)‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (fourierCoeff_le_l1 φ (n-h)) 2
  have hz (n) : Integrable (Z n) p.toMeasure := (hi n).mul_const (w n)
  have hb (n) : (∫ h, Z n h ∂p.toMeasure) ≤ C*w n := by
    change (∫ h, ‖fourierCoeff φ (n-h)‖^2*w n ∂p.toMeasure) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (expected_shifted_coeff hV hv p hp hφ hs hL hδ n) (hw₀ n)
  have hsum : Summable fun n => ∫ h, Z n h ∂p.toMeasure := (hw.mul_left C).of_nonneg_of_le
    (fun n => integral_nonneg (hpos n)) hb
  have hnorm : Summable fun n => ∫ h, ‖Z n h‖ ∂p.toMeasure := by
    simpa only [Real.norm_of_nonneg (hpos _ _)] using hsum
  change (∫ h, ∑' n, Z n h ∂p.toMeasure) ≤ _
  rw [← integral_tsum_of_summable_integral_norm hz hnorm]
  exact (hsum.tsum_le_tsum hb (hw.mul_left C)).trans_eq (tsum_mul_left)

end Littlewood
