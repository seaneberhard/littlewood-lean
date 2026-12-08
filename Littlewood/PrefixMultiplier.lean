module

public import Littlewood.PrefixCrossing
public import Littlewood.Truncation

@[expose] public section

/-! A one-sided multiplier sees only the lower frequencies of a polynomial.
Apply finite Bessel to its three contributions to the integer template. -/
noncomputable section
open MeasureTheory
namespace Littlewood

theorem cm_l2 (f : C(Torus,ℂ)) : MemLp (f : Torus → ℂ) 2 torusHaar :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem cm_int (f : C(Torus,ℂ)) : Integrable (f : Torus → ℂ) torusHaar :=
  (cm_l2 f).integrable (by norm_num)

private theorem square_triple (a b c : ℂ) :
    ‖a-b-c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := (norm_sub_le (a-b) c).trans (add_le_add_left (norm_sub_le a b) _)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖a‖-‖b‖),
    sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

theorem prefix_multiplier_bound (S : Finset ℤ) (a : ℤ → ℂ) (b : ℤ → ℤ) (k : ℤ)
    (u : C(Torus,ℂ)) (hu : ∀ x, ‖u x‖ ≤ 1) (hspec : ∀ n : ℤ, n < 0 → fourierCoeff u n = 0) :
    prefixEnergy S b k ≤ 3*((∫ x, ‖u x*trigPoly S a x‖^2 ∂torusHaar) +
      (∑ i ∈ freqPrefix S k, ‖a i-(b i:ℂ)‖^2) +
      (∑ i ∈ freqPrefix S k, ‖(b i:ℂ)‖)^2 * ∫ x, ‖u x-1‖^2 ∂torusHaar) := by
  let J := freqPrefix S k
  let G := trigPoly S a
  let B := trigPoly J (fun i => (b i:ℂ))
  let D := trigPoly J (fun i => a i-(b i:ℂ))
  let U := u*G
  let V := u*D
  let W := (u-1)*B
  let L := ∑ i ∈ J, ‖(b i:ℂ)‖
  have hL (x) : ‖B x‖ ≤ L := by
    rw [show B = _ from rfl,trigPoly_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul,norm_character,mul_one])
  have hlow (n) (hn : n ∈ J) : fourierCoeff U n = fourierCoeff (fun x => u x*trigPoly J a x) n := by
    change fourierCoeff (fun x => u x*trigPoly S a x) n = _
    simp only [coeff_trigPoly_mul _ _ (cm_int u)]
    symm; apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hout
    have him : k < i := by simpa [J,freqPrefix,hi] using hout
    rw [hspec (n-i) (sub_neg.mpr ((Finset.mem_filter.mp hn).2.trans_lt him)),mul_zero]
  have hpoly (x) : trigPoly J a x-D x = B x := by
    simp only [D,B,trigPoly_apply,sub_mul,Finset.sum_sub_distrib]; abel
  have he (n) (hn : n ∈ J) : fourierCoeff U n-fourierCoeff V n-fourierCoeff W n = (b n:ℂ) := by
    rw [hlow n hn]
    let U' := u*trigPoly J a
    change fourierCoeff (⇑U') n - fourierCoeff (⇑V) n - fourierCoeff (⇑W) n = _
    have hsub : Integrable (fun x => U' x-V x) torusHaar := (cm_int U').sub (cm_int V)
    rw [← coeff_sub (cm_int U') (cm_int V),← coeff_sub hsub (cm_int W)]
    have eq : (fun x => U' x-V x-W x) = ⇑B := by
      funext x; change u x*trigPoly J a x-u x*D x-(u x-1)*B x = B x
      rw [← mul_sub, hpoly]; ring
    rw [eq,show B = _ from rfl,coeff_trigPoly,if_pos hn]
  have hD : (∫ x, ‖V x‖^2 ∂torusHaar) ≤ ∑ i ∈ J, ‖a i-(b i:ℂ)‖^2 := by
    rw [← finite_parseval J (fun i => a i-(b i:ℂ))]
    apply integral_mono ((cm_l2 V).integrable_norm_pow (p := 2) (by decide)) ((cm_l2 D).integrable_norm_pow (p := 2) (by decide))
    intro x; apply pow_le_pow_left₀ (norm_nonneg _); change ‖u x*D x‖ ≤ ‖D x‖
    rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (hu x) (norm_nonneg (D x))
  have hW : (∫ x, ‖W x‖^2 ∂torusHaar) ≤ L^2*(∫ x, ‖u x-1‖^2 ∂torusHaar) := by
    rw [← integral_const_mul]
    apply integral_mono ((cm_l2 W).integrable_norm_pow (p := 2) (by decide))
      (((cm_l2 (u-1)).integrable_norm_pow (p := 2) (by decide)).const_mul _)
    intro x; change ‖(u x-1)*B x‖^2 ≤ _
    rw [norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL x) 2) (sq_nonneg _)
  have hsum : prefixEnergy S b k ≤ ∑ i ∈ J, 3*(‖fourierCoeff U i‖^2+‖fourierCoeff V i‖^2+‖fourierCoeff W i‖^2) := by
    apply Finset.sum_le_sum; intro i hi
    rw [← norm_int_complex_sq,← he i hi]; exact square_triple _ _ _
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (bessel_finite J (cm_l2 U)) ((bessel_finite J (cm_l2 V)).trans hD))
    ((bessel_finite J (cm_l2 W)).trans hW)) (by norm_num))

end Littlewood
