module

public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

/-! Lemma 2.24: an integer-valued function on a finite cyclic group whose
normalized Fourier norm is below 9/8 is a signed character on a coset.
We use a four-term dual polynomial in place of the probabilistic proof. -/
noncomputable section
open Finset AddChar
namespace Littlewood

private theorem fourTerm_bound (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖3 + 3*x + 3*y - x*y‖ ≤ 8 := by
  have he : 3 + 3*x + 3*y - x*y = 3*(1+x) + y*(3-x) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, hy, one_mul]
  norm_num
  have hplus : ‖1+x‖^2 = 2+2*x.re := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm x, hx]
    simp; ring
  have hminus : ‖3-x‖^2 = 10-6*x.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm x, hx]
    norm_num [Complex.mul_re, Complex.normSq_apply]
    ring
  nlinarith [sq_nonneg (‖1+x‖ - ‖3-x‖), norm_nonneg (1+x), norm_nonneg (3-x)]

variable {N : ℕ} [NeZero N]
def cyclicFourierCoeff (v : ZMod N → ℤ) (j : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft (fun n => (v n : ℂ)) j

def cyclicNorm (v : ZMod N → ℤ) : ℝ := ∑ j, ‖cyclicFourierCoeff v j‖

theorem cyclicNorm_eq (v : ZMod N → ℤ) :
    cyclicNorm v = (N : ℝ)⁻¹ * ∑ j, ‖ZMod.dft (fun n => (v n : ℂ)) j‖ := by
  simp [cyclicNorm, cyclicFourierCoeff, norm_mul, Finset.mul_sum]

private theorem synth (v : ZMod N → ℤ) (t : ZMod N) :
    (v t : ℂ) = ∑ j, cyclicFourierCoeff v j * ZMod.stdAddChar (j*t) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (fun n => (v n : ℂ))) t
  change (ZMod.dft.symm (ZMod.dft (fun n => (v n : ℂ)))) t = _ at h
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [cyclicFourierCoeff, smul_eq_mul]
  ring

private theorem abs_le_cyclicNorm (v : ZMod N → ℤ) (t : ZMod N) :
    (|v t| : ℝ) ≤ cyclicNorm v := by
  calc
    (|v t| : ℝ) = ‖(v t : ℂ)‖ := by simp [Complex.norm_intCast]
    _ ≤ ∑ j, ‖cyclicFourierCoeff v j * ZMod.stdAddChar (j*t)‖ := by
      rw [synth]; exact norm_sum_le _ _
    _ = _ := by simp [cyclicNorm, norm_mul]

theorem one_le_cyclicNorm (v : ZMod N → ℤ) (hv : v ≠ 0) : 1 ≤ cyclicNorm v := by
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by simpa [funext_iff] using hv
  have h : (1 : ℤ) ≤ |v t| := by have := abs_pos.mpr ht; omega
  exact (show (1:ℝ) ≤ (|v t| : ℝ) by exact_mod_cast h).trans (abs_le_cyclicNorm v t)

private theorem dual_bound (v : ZMod N → ℤ) (t x y : ZMod N) (s r : ℤ)
    (hs : |s| = 1) (hr : |r| = 1) :
    (|(3*v t + 3*s*v (t+x) + 3*r*v (t+y) - s*r*v (t+x+y))| : ℝ) ≤
      8 * cyclicNorm v := by
  let χ (j n : ZMod N) := ZMod.stdAddChar (j*n)
  have hχnorm (j a : ZMod N) : ‖χ j a‖ = 1 := by simp [χ]
  have hs' : ‖(s : ℂ)‖ = 1 := by simpa [Complex.norm_intCast] using congrArg (fun n : ℤ => (n : ℝ)) hs
  have hr' : ‖(r : ℂ)‖ = 1 := by simpa [Complex.norm_intCast] using congrArg (fun n : ℤ => (n : ℝ)) hr
  let W (j : ZMod N) := 3 + 3*((s:ℂ)*χ j x) + 3*((r:ℂ)*χ j y) -
    ((s:ℂ)*χ j x)*((r:ℂ)*χ j y)
  have he : ((3*v t + 3*s*v (t+x) + 3*r*v (t+y) - s*r*v (t+x+y) : ℤ) : ℂ) =
      ∑ j, cyclicFourierCoeff v j * χ j t * W j := by
    push_cast
    rw [synth v t, synth v (t+x), synth v (t+y), synth v (t+x+y)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [W, χ, mul_add, map_add_eq_mul]
    ring
  have hw (j : ZMod N) : ‖W j‖ ≤ 8 := fourTerm_bound _ _
    (by rw [norm_mul, hs', hχnorm, one_mul]) (by rw [norm_mul, hr', hχnorm, one_mul])
  calc
    _ = ‖((3*v t + 3*s*v (t+x) + 3*r*v (t+y) - s*r*v (t+x+y) : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      push_cast
      rfl
    _ ≤ ∑ j, ‖cyclicFourierCoeff v j * χ j t * W j‖ := he ▸ norm_sum_le _ _
    _ ≤ ∑ j, 8 * ‖cyclicFourierCoeff v j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, hχnorm, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw j) (norm_nonneg _)
    _ = _ := by simp [cyclicNorm, Finset.mul_sum]

private theorem unit_or_zero {v : ZMod N → ℤ} (hM : cyclicNorm v < 9/8) (t : ZMod N) :
    v t = -1 ∨ v t = 0 ∨ v t = 1 := by
  have h : (|v t| : ℝ) < 2 := lt_of_le_of_lt (abs_le_cyclicNorm v t) (by linarith)
  have h' : |v t| < 2 := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_lt.mp h'
  omega

theorem ternary_rigidity {v : ZMod N → ℤ} (hM : cyclicNorm v < 9/8)
    {a b c : ZMod N} (ha : v a ≠ 0) (hb : v b ≠ 0) (hc : v c ≠ 0) :
    v (a+b-c) = v a * v b * v c := by
  have hunit (z : ZMod N) (hz : v z ≠ 0) : v z = -1 ∨ v z = 1 := by
    rcases unit_or_zero hM z with h|h|h <;> simp_all
  have hsign (k : ZMod N) (hk : v k ≠ 0) : |v c * v k| = 1 := by
    rcases hunit c hc with hc|hc <;> rcases hunit k hk with hk|hk <;> simp [hc,hk]
  have h := dual_bound v c (a-c) (b-c) (v c * v a) (v c * v b) (hsign a ha) (hsign b hb)
  rw [show c+(a-c) = a by abel, show a+(b-c) = a+b-c by abel,
      show c+(b-c) = b by abel] at h
  have hz : |3*v c + 3*(v c*v a)*v a + 3*(v c*v b)*v b -
      (v c*v a)*(v c*v b)*v (a+b-c)| < 9 := by
    exact_mod_cast (lt_of_le_of_lt h (by linarith : 8*cyclicNorm v < 9))
  rcases hunit a ha with h₁|h₁ <;> rcases hunit b hb with h₂|h₂ <;>
    rcases hunit c hc with h₃|h₃ <;> rcases unit_or_zero hM (a+b-c) with h₄|h₄|h₄ <;>
    simp_all

/-- The coset, its overall sign, and its sign character (expressed in ℤ). -/
theorem cyclic_rigidity (v : ZMod N → ℤ) (hv : v ≠ 0) (hM : cyclicNorm v < 9/8) :
    ∃ (H : AddSubgroup (ZMod N)) (b : ZMod N) (ε : ℤ) (ψ : H → ℤ),
      |ε| = 1 ∧ ψ 0 = 1 ∧ (∀ x, |ψ x| = 1) ∧ (∀ x y, ψ (x+y) = ψ x * ψ y) ∧
      (∀ x : H, v (b+x) = ε * ψ x) ∧ (∀ x, x ∉ H → v (b+x) = 0) := by
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by simpa [funext_iff] using hv
  have sign (x : ZMod N) (hx : v x ≠ 0) : |v x| = 1 := by
    rcases unit_or_zero hM x with hh|hh|hh <;> simp_all
  have hb2 : v b * v b = 1 := by rcases unit_or_zero hM b with h|h|h <;> simp_all
  let H : AddSubgroup (ZMod N) := {
    carrier := {x | v (b+x) ≠ 0}
    zero_mem' := by simpa using hb
    add_mem' := by
      intro x y hx hy
      change v (b+(x+y)) ≠ 0
      rw [show b+(x+y) = (b+x)+(b+y)-b by abel, ternary_rigidity hM hx hy hb]
      exact mul_ne_zero (mul_ne_zero hx hy) hb
    neg_mem' := by
      intro x hx
      change v (b+ -x) ≠ 0
      rw [show b+ -x = b+b-(b+x) by abel, ternary_rigidity hM hb hb hx]
      exact mul_ne_zero (mul_ne_zero hb hb) hx }
  refine ⟨H, b, v b, fun x => v b * v (b+x), sign b hb, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hb2
  · intro x; rw [abs_mul, sign b hb, sign _ x.property, one_mul]
  · intro x y
    change v b * v (b+((x : ZMod N)+y)) = _
    rw [show b+((x : ZMod N)+y) = (b+x)+(b+y)-b by abel,
      ternary_rigidity hM x.property y.property hb]
    ring
  · intro x; simp [← mul_assoc, hb2]
  · intro x hx; by_contra hn; exact hx hn

end Littlewood
