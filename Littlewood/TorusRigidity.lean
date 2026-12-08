module

public import Littlewood.Coefficients
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-! The pointwise domination argument on the two-torus in Theorem 4.1. -/
noncomputable section
open AddCircle MeasureTheory Complex
namespace Littlewood

abbrev Torus := AddCircle (1 : ℝ)
abbrev torusHaar : Measure Torus := AddCircle.haarAddCircle

def trigPoly (S : Finset ℤ) (a : ℤ → ℂ) : C(Torus,ℂ) := ∑ i ∈ S, a i • fourier i

theorem trigPoly_apply (S : Finset ℤ) (a : ℤ → ℂ) (x : Torus) :
    trigPoly S a x = ∑ i ∈ S, a i * fourier i x := by
  simp [trigPoly, ContinuousMap.sum_apply, smul_eq_mul]

theorem finite_parseval (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x, ‖trigPoly S a x‖ ^ 2 ∂torusHaar) = ∑ i ∈ S, ‖a i‖^2 := by
  let F := trigPoly S a
  have he := ContinuousMap.inner_toLp torusHaar F F
  have hmap : ContinuousMap.toLp (E := ℂ) 2 torusHaar ℂ F =
      ∑ i ∈ S, a i • fourierLp 2 i := by
    unfold F trigPoly
    rw [map_sum]
    simp only [map_smul, fourierLp]
  rw [hmap, orthonormal_fourier.inner_sum] at he
  simp only [Complex.conj_mul', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal] at he
  exact_mod_cast he.symm

private theorem coeff_zero_of_trig_zero (S : Finset ℤ) (a : ℤ → ℂ)
    (h : ∀ x, trigPoly S a x = 0) : ∀ i ∈ S, a i = 0 := by
  have he := finite_parseval S a
  simp only [h,norm_zero,zero_pow (by decide : 2 ≠ 0), integral_zero] at he
  intro i hi
  have hh := Finset.single_le_sum (fun j (_ : j ∈ S) => sq_nonneg ‖a j‖) hi
  have hz : ‖a i‖ ≤ 0 := by nlinarith
  exact norm_le_zero_iff.mp hz

def biPoly (R S : Finset ℤ) (a : ℤ → ℤ → ℤ) (z w : Torus) : ℂ :=
  trigPoly R (fun i => trigPoly S (fun j => (a i j:ℂ)) w) z

private theorem trigPoly_at_zero (S : Finset ℤ) (a : ℤ → ℂ) :
    trigPoly S a 0 = ∑ i ∈ S, a i := by
  simp only [trigPoly_apply, fourier_eval_zero, mul_one]

theorem finite_parseval₂ (R S : Finset ℤ) (a : ℤ → ℤ → ℤ) :
    (∫ w, ∫ z, ‖biPoly R S a z w‖^2 ∂torusHaar ∂torusHaar) =
      ∑ i ∈ R, ∑ j ∈ S, (a i j : ℝ)^2 := by
  unfold biPoly
  simp_rw [finite_parseval]
  rw [integral_finsetSum]
  · simp only [finite_parseval, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro i _
    exact ((trigPoly S (fun j => (a i j:ℂ))).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem chord_integral : (∫ w : Torus, ‖1-fourier 1 w‖^2 ∂torusHaar) = 2 := by
  let a : ℤ → ℂ := fun i => if i = 0 then 1 else -1
  have h := finite_parseval ({0,1} : Finset ℤ) a
  have hv (w : Torus) : trigPoly {0,1} a w = 1-fourier 1 w := by
    simp [a,trigPoly_apply,fourier_zero,sub_eq_add_neg]
  simpa [hv,a,one_add_one_eq_two] using h

/-- An integer Laurent polynomial Q which vanishes at z=1 and satisfies
|Q(z,w)| ≤ |1-w| on the whole torus has all its coefficients zero.
In the paper this is applied with Q = (1-z)P. Here z,w are additive angles. -/
theorem torus_chord_rigidity (R S : Finset ℤ) (a : ℤ → ℤ → ℤ)
    (hzero : ∀ w, biPoly R S a 0 w = 0)
    (hdom : ∀ z w, ‖biPoly R S a z w‖ ≤ ‖1-fourier 1 w‖) :
    ∀ i ∈ R, ∀ j ∈ S, a i j = 0 := by
  apply coefficient_rigidity R S a
  · have hz (z : Torus) : biPoly R S a z 0 = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [fourier_eval_zero, sub_self, norm_zero] using hdom z 0
    have hh := coeff_zero_of_trig_zero R (fun i => ∑ j ∈ S, (a i j:ℂ))
      (by intro z; simpa [biPoly, trigPoly_at_zero] using hz z)
    intro i hi
    have hh' : (∑ j ∈ S, (a i j:ℂ)) = 0 := hh i hi
    exact_mod_cast hh'
  · have hz (w : Torus) : trigPoly S (fun j => ∑ i ∈ R, (a i j:ℂ)) w = 0 := by
      have hh := hzero w
      rw [biPoly, trigPoly_at_zero] at hh
      simp only [trigPoly_apply] at hh ⊢
      simp only [Finset.sum_mul]
      rwa [Finset.sum_comm]
    have hh := coeff_zero_of_trig_zero S _ hz
    intro j hj
    have hh' : (∑ i ∈ R, (a i j:ℂ)) = 0 := hh j hj
    exact_mod_cast hh'
  · have hw (w : Torus) : (∫ z, ‖biPoly R S a z w‖^2 ∂torusHaar) ≤ ‖1-fourier 1 w‖^2 := by
      calc
        _ ≤ ∫ _ : Torus, ‖1-fourier 1 w‖ ^ 2 ∂torusHaar := by
          apply integral_mono _ (integrable_const _)
          · intro z; exact pow_le_pow_left₀ (norm_nonneg _) (hdom z w) 2
          · exact ((trigPoly R _).continuous.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        _ = _ := by simp
    have hmax : (∫ w, ∫ z, ‖biPoly R S a z w‖ ^ 2 ∂torusHaar ∂torusHaar) ≤
        ∫ w : Torus, ‖1-fourier 1 w‖^2 ∂torusHaar := by
      apply integral_mono _ _ hw
      · simp only [biPoly,finite_parseval]
        apply integrable_finsetSum
        intro i _
        exact ((trigPoly S _).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · have hc : Continuous (fun w : Torus => ‖1-fourier 1 w‖^2) :=
          (continuous_const.sub (fourier 1).continuous).norm.pow 2
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [finite_parseval₂, chord_integral] at hmax
    exact_mod_cast hmax

end Littlewood
