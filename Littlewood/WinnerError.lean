module

public import Littlewood.HeavyClass

@[expose] public section

/-! The winner estimate of Lemma 3.13(b), with explicit dependence on the
number of classes only on the mixed fourth-moment term. -/
noncomputable section
open MeasureTheory Finset Real
namespace Littlewood

private theorem cauchy_count {α : Type*} (S : Finset α) (a : α → ℝ) :
    (∑ i ∈ S, a i)^2 ≤ S.card * ∑ i ∈ S, (a i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) S (fun _ => 1) a

def mixedSum {ι : Type*} [DecidableEq ι] (I : Finset ι) (v : ι → ℤ → ℂ) (n : ℤ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I.erase i, ‖v i n‖*‖v j n‖

private theorem off_winner {ι : Type*} [DecidableEq ι] (I : Finset ι) (v : ι → ℤ → ℂ) (n : ℤ)
    {k : ι} (hk : k ∈ I) (hmax : ∀ i ∈ I, ‖v i n‖ ≤ ‖v k n‖) :
    ‖∑ i ∈ I.erase k, v i n‖^2 ≤ I.card * mixedSum I v n := by
  let J := I.erase k
  have h₁ (i) (hi : i ∈ J) : ‖v i n‖^2 ≤ ∑ j ∈ I.erase i, ‖v i n‖*‖v j n‖ := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (hmax i (mem_of_mem_erase hi)) (norm_nonneg _)).trans
      (single_le_sum (fun j _ => mul_nonneg (norm_nonneg (v i n)) (norm_nonneg (v j n)))
        (mem_erase.mpr ⟨(ne_of_mem_erase hi).symm,hk⟩))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply (cauchy_count J (fun i => ‖v i n‖)).trans
  apply mul_le_mul (by exact_mod_cast card_le_card (erase_subset k I)) _ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact (sum_le_sum h₁).trans (sum_le_sum_of_subset_of_nonneg (erase_subset k I)
    (fun i _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem mixedSum_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (v : ι → ℤ → ℂ) {e : ℝ} (hcross : ∀ i ∈ I, ∀ j ∈ I.erase i,
      (∑ n ∈ X, (‖v i n‖*‖v j n‖)^2) ≤ e) :
    (∑ n ∈ X, mixedSum I v n) ≤ (I.card:ℝ)^2 * sqrt (X.card*e) := by
  have hpair (i) (hi : i ∈ I) (j) (hj : j ∈ I.erase i) :
      (∑ n ∈ X, ‖v i n‖*‖v j n‖) ≤ sqrt (X.card*e) := by
    apply Real.le_sqrt_of_sq_le
    exact (cauchy_count X _).trans (mul_le_mul_of_nonneg_left (hcross i hi j hj) (Nat.cast_nonneg _))
  unfold mixedSum; rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ I, I.card*sqrt (X.card*e) := by
      apply sum_le_sum; intro i hi; rw [sum_comm]
      apply (sum_le_sum (fun j hj => hpair i hi j hj)).trans
      simpa using mul_le_mul_of_nonneg_right
        (show ((I.erase i).card:ℝ) ≤ I.card by exact_mod_cast card_le_card (erase_subset i I))
        (Real.sqrt_nonneg (X.card*e))
    _ = _ := by simp; ring

/-- The error on X of the largest component is at most twice the error of
the sum plus a uniform multiple of the square root of the cross moment.
For fixed I, |X|=O(t) and e=o(t), the second term is o(t). -/
theorem winner_error_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (v : ι → ℤ → ℂ) (w : ℤ → ℂ) (winner : ℤ → ι) {D e : ℝ}
    (hw : ∀ n ∈ X, winner n ∈ I ∧ ∀ i ∈ I, ‖v i n‖ ≤ ‖v (winner n) n‖)
    (hsum : (∑ n ∈ X, ‖w n-∑ i ∈ I, v i n‖^2) ≤ D)
    (hcross : ∀ i ∈ I, ∀ j ∈ I.erase i, (∑ n ∈ X, (‖v i n‖*‖v j n‖)^2) ≤ e) :
    (∑ n ∈ X, ‖w n-v (winner n) n‖^2) ≤ 2*D+2*(I.card:ℝ)^3*sqrt (X.card*e) := by
  have hpoint (n) (hn : n ∈ X) :
      ‖w n-v (winner n) n‖^2 ≤ 2*‖w n-∑ i ∈ I, v i n‖^2+2*I.card*mixedSum I v n := by
    obtain ⟨hk,hm⟩ := hw n hn
    have h := off_winner I v n hk hm
    let A := w n-∑ i ∈ I, v i n
    let B := ∑ i ∈ I.erase (winner n), v i n
    have hab : w n - v (winner n) n = A+B := by
      dsimp only [A,B]; rw [← sum_erase_add _ _ hk]; abel
    rw [hab]; change ‖A+B‖^2 ≤ 2*‖A‖^2+_
    change ‖B‖^2 ≤ _ at h
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2,sq_nonneg (‖A‖-‖B‖),h]
  apply (sum_le_sum hpoint).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  calc
    _ ≤ 2*D + 2*I.card*((I.card:ℝ)^2*sqrt (X.card*e)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num)) (mul_le_mul_of_nonneg_left
        (mixedSum_bound I X v hcross) (by positivity))
    _ = _ := by ring

end Littlewood
