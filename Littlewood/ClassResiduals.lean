module

public import Littlewood.SpectralVectors

@[expose] public section

/-! The full-prefix residual bound in Lemma 3.13(a), in ℓ²(ℤ). -/
noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace
namespace Littlewood

private theorem fiber_leakage {ι : Type*} [DecidableEq ι] (X : Finset ℤ) (v : ι → SpectralVector)
    (winner : ℤ → ι) (i j : ι) {e : ℝ} (hw : ∀ n ∈ X, ‖v i n‖ ≤ ‖v (winner n) n‖)
    (hmix : ∑ n ∈ X, (‖v i n‖*‖v j n‖)^2 ≤ e) :
    (∑ n ∈ X.filter (fun n => winner n = j), ‖v i n‖^2) ≤ sqrt (X.card*e) := by
  let a n := ‖v i n‖*‖v j n‖
  calc
    _ ≤ ∑ n ∈ X.filter (fun n => winner n = j), a n := by
      apply sum_le_sum; intro n hn
      obtain ⟨hn,hj⟩ := mem_filter.mp hn
      have h := hw n hn; rw [hj] at h
      exact (sq _).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    _ ≤ ∑ n ∈ X, a n := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) X (fun _ => 1) a
      exact (by simpa using h : (∑ n ∈ X,a n)^2 ≤ X.card*∑ n ∈ X,(a n)^2).trans
        (mul_le_mul_of_nonneg_left hmix (Nat.cast_nonneg _))

private theorem residual_norm_bound {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (I : Finset ι) (r : ι → E) (z : E) {i : ι} (hi : i ∈ I)
    {A V D : ℝ} (hA : 0 ≤ A) (hpair : ∀ j ∈ I.erase i, ‖⟪r i,r j⟫_ℂ‖ ≤ A)
    (hz : ‖⟪r i,z⟫_ℂ‖ ≤ V) (hD : ‖(∑ j ∈ I, r j)+z‖^2 ≤ D) :
    ‖r i‖^2 ≤ D+2*(V+I.card*A) := by
  let d := (∑ j ∈ I, r j)+z
  have he : ⟪r i,r i⟫_ℂ = (⟪r i,d⟫_ℂ-⟪r i,z⟫_ℂ)-(∑ j ∈ I.erase i, ⟪r i,r j⟫_ℂ) := by
    dsimp only [d]; rw [inner_add_right,add_sub_cancel_right,inner_sum,← sum_erase_add _ _ hi]; abel
  have hself : ‖⟪r i,r i⟫_ℂ‖ = ‖r i‖^2 := by simp [inner_self_eq_norm_sq_to_K]
  have hsum : ‖∑ j ∈ I.erase i, ⟪r i,r j⟫_ℂ‖ ≤ I.card*A := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum hpair).trans
    simpa using mul_le_mul_of_nonneg_right (show ((I.erase i).card:ℝ) ≤ I.card by exact_mod_cast card_le_card (erase_subset i I)) hA
  have hmain : ‖r i‖^2 ≤ (‖r i‖*‖d‖+V)+I.card*A := by
    rw [← hself,he]
    apply (norm_sub_le ..).trans
    exact add_le_add ((norm_sub_le ..).trans (add_le_add (norm_inner_le_norm ..) hz)) hsum
  change ‖d‖^2 ≤ D at hD
  nlinarith only [sq_nonneg (‖r i‖-‖d‖),hD,hmain]

def assignedVector {ι : Type*} [DecidableEq ι] (X : Finset ℤ) (w : ℤ → ℂ)
    (winner : ℤ → ι) (i : ι) : SpectralVector := maskVector (X.filter (fun n => winner n = i)) w

/-- Inputs are global prefix correlations of distinct classes, their mixed
fourth moments on X, and the three bounds on the remainder. In the application,
R=O(t/l²), V=O(t/l²), Z=O(t/l⁴), B=O(t), and u,e=o(t). -/
theorem class_residual_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (v : ι → SpectralVector) (z : SpectralVector) (w : ℤ → ℂ) (winner : ℤ → ι)
    {u e B R V Z : ℝ} (hu : 0 ≤ u)
    (hw : ∀ n ∈ X, ∀ i ∈ I, ‖v i n‖ ≤ ‖v (winner n) n‖)
    (hB : (∑ n ∈ X, ‖w n‖^2) ≤ B) (hZ : (∑ n ∈ X, ‖z n‖^2) ≤ Z)
    (hglob : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖⟪v i,v j⟫_ℂ‖ ≤ u)
    (hmix : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ n ∈ X, (‖v i n‖*‖v j n‖)^2) ≤ e)
    (hV : ∀ i ∈ I, ‖⟪v i,z⟫_ℂ‖ ≤ V)
    (hR : ‖(∑ i ∈ I, (v i-assignedVector X w winner i))+z‖^2 ≤ R) :
    ∀ i ∈ I, ‖v i-assignedVector X w winner i‖^2 ≤ R+
      2*((V+sqrt Z*sqrt B)+I.card*(u+2*sqrt (sqrt (X.card*e))*sqrt B)) := by
  let b := assignedVector X w winner
  let Y i := X.filter (fun n => winner n = i)
  have hsubset (i) (f : ℤ → ℂ) : (∑ n ∈ Y i, ‖f n‖^2) ≤ ∑ n ∈ X, ‖f n‖^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => sq_nonneg _)
  have hcross (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hne : i ≠ j) :
      ‖⟪v i,b j⟫_ℂ‖ ≤ sqrt (sqrt (X.card*e))*sqrt B := by
    apply maskVector_inner_bound
    · exact fiber_leakage X v winner i j (fun n hn => hw n hn i hi) (hmix i hi j hj hne)
    · exact (hsubset j w).trans hB
  intro i hi
  apply residual_norm_bound I (fun j => v j-b j) z hi (by positivity) _ _ hR
  · intro j hj
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    have hd : Disjoint (Y i) (Y j) := Finset.disjoint_left.mpr (fun n hni hnj =>
      hji ((mem_filter.mp hnj).2.symm.trans (mem_filter.mp hni).2))
    have hzero : ⟪b i,b j⟫_ℂ = 0 := maskVector_orthogonal _ _ w hd
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hzero,sub_zero]
    apply (norm_sub_le ..).trans
    have hsym := hcross j hj i hi hji
    rw [norm_inner_symm] at hsym
    linarith only [norm_sub_le ⟪v i,v j⟫_ℂ ⟪v i,b j⟫_ℂ,hglob i hi j hj hji.symm,hcross i hi j hj hji.symm,hsym]
  · rw [inner_sub_left]
    apply (norm_sub_le ..).trans (add_le_add (hV i hi) ?_)
    rw [norm_inner_symm]
    exact maskVector_inner_bound z (Y i) w ((hsubset i _).trans hZ) ((hsubset i _).trans hB)

end Littlewood
