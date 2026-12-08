module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Real inequalities at the ends of Lemmas 4.14 and 4.15. The rational
Taylor comparisons below are proved in the kernel. -/
namespace Littlewood.Diagrams
open Real

private theorem log_lower (x y : ℝ) (hy : 0 < y) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : (∑ m ∈ Finset.range 9, x^m / m.factorial) + x^9*10/(362880*9) < y) :
    x < log y := by
  apply (lt_log_iff_exp_lt hy).mpr
  exact (exp_bound' (n := 9) hx hx' (by decide)).trans_lt (by convert h using 1; norm_num [Nat.factorial])

private theorem threshold_upper : 4/π*log 2 < (0.88255 : ℝ) := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
  linarith [pi_gt_d6, log_two_lt_d9]

/-- The three final scalar comparisons of Lemma 4.15. -/
theorem bisection_margins :
    4/π*log 2 < log 2.42 ∧
    4/π*log 2 < log 2.408 + 1^2/(48*(2.42-0.31*1)^2) ∧
    4/π*log 2 < log 2.395 + 1.8^2/(48*(2.42-0.31*1.8)^2) := by
  have h₀ : (0.8837:ℝ) < log 2.42 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₁ : (0.8787:ℝ) < log 2.408 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₂ : (0.8733:ℝ) < log 2.395 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor
  · linarith [threshold_upper]
  constructor <;> norm_num <;> linarith [threshold_upper]

/-- A smaller uniform margin suffices to lower the Mahler cutoff to 7/4. -/
theorem low_seven_quarters_margin :
    (1/14+1/1000 : ℝ) < (2/3)*log 1.75+(1/3)*log 2.75-2/π := by
  have h₁ : (0.5595:ℝ) < log 1.75 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₂ : (0.3184:ℝ) < log 1.375 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ,Nat.factorial]
  have l : log 2.75=log 2+log 1.375 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have pi : 2/π < (0.637:ℝ) := (div_lt_iff₀ pi_pos).mpr (by linarith only [pi_gt_d6])
  rw [l]; linarith only [h₁,h₂,log_two_gt_d9,pi]

/-- Both lower estimates in Lemma 4.14 exceed 1/14 + 0.0075. -/
theorem low_scale_margins :
    (1/14+0.0075 : ℝ) < (2/3)*log 1.8 + (1/3)*log 2.8 - 2/π ∧
    (1/14+0.0075 : ℝ) < (2*log 2-5/4-1/72+19/225)/π + 4/303 := by
  have h₁ : (0.587:ℝ) < log 1.8 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₂ : (0.336:ℝ) < log 1.4 := by
    apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlog : log 2.8 = log 2 + log 1.4 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [hlog]
    have hh : 2/π < (0.637:ℝ) := (div_lt_iff₀ pi_pos).mpr (by linarith [pi_gt_d6])
    linarith [log_two_gt_d9]
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ pi_pos]
    linarith [pi_lt_d6,log_two_gt_d9]

end Littlewood.Diagrams
