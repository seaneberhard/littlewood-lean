module

public import Littlewood.ScaleSeparation
public import Littlewood.IntervalReduction

@[expose] public section

/-! Grouping integer jumps at a frequency scale. Moving a jump from a to b
can change the primitive at exactly the integers in [min(a,b),max(a,b)). -/
noncomputable section
open Finset Real
namespace Littlewood

/-- A finite maximal separated family covers the original points. -/
theorem endpoint_net (H : Finset ℤ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ R ⊆ H, (∀ a ∈ H, ∃ b ∈ R, |(a:ℝ)-b| ≤ w) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → w < |(a:ℝ)-b| := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | @insert a H ha ih =>
    obtain ⟨R,hR,hcover,hsep⟩ := ih
    by_cases h : ∃ b ∈ R, |(a:ℝ)-b| ≤ w
    · exact ⟨R,hR.trans (subset_insert ..),fun j hj => (mem_insert.mp hj).elim (fun e => e ▸ h)
        (fun hj => hcover j hj),hsep⟩
    · refine ⟨insert a R,insert_subset_insert _ hR,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact ⟨j,mem_insert_self ..,by simpa using hw⟩
        · obtain ⟨b,hb,hd⟩ := hcover j hj
          exact ⟨b,mem_insert_of_mem hb,hd⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with ei|hi
        · subst i; rcases mem_insert.mp hj with ej|hj
          · exact (hij ej.symm).elim
          · exact lt_of_not_ge (fun e => h ⟨j,hj,e⟩)
        · rcases mem_insert.mp hj with ej|hj
          · subst j; rw [abs_sub_comm]; exact lt_of_not_ge (fun e => h ⟨i,hi,e⟩)
          · exact hsep i hi j hj hij

def jumpPrefix {ι : Type*} (I : Finset ι) (v f : ι → ℤ) (n : ℤ) :=
  ∑ i ∈ I, if f i ≤ n then v i else 0

def jumpMass {ι : Type*} (I : Finset ι) (v r : ι → ℤ) (a : ℤ) :=
  ∑ i ∈ I.filter (fun j => r j=a), v i

theorem regroup_jumps {ι : Type*} (I : Finset ι) (v r : ι → ℤ) (R : Finset ℤ)
    (hR : ∀ i ∈ I, r i ∈ R) (n : ℤ) :
    jumpPrefix I v r n = ∑ a ∈ R, if a ≤ n then jumpMass I v r a else 0 := by
  rw [jumpPrefix,← sum_fiberwise_of_maps_to hR]
  apply sum_congr rfl; intro a _
  by_cases ha : a ≤ n
  · rw [if_pos ha]; apply sum_congr rfl
    intro i hi; rw [(mem_filter.mp hi).2,if_pos ha]
  · rw [if_neg ha]; apply sum_eq_zero
    intro i hi; rw [(mem_filter.mp hi).2,if_neg ha]

/-- If every compressed jump cancels, the support of the original
primitive has size at most the total distance moved by its endpoints. -/
theorem support_of_vanishing_clusters {ι : Type*} (I : Finset ι) (v f r : ι → ℤ)
    (S : Finset ℤ) (hs : ∀ n ∈ S, jumpPrefix I v f n ≠ 0)
    (R : Finset ℤ) (hR : ∀ i ∈ I, r i ∈ R)
    (hz : ∀ a ∈ R, jumpMass I v r a=0) :
    (S.card:ℝ) ≤ ∑ i ∈ I, |(f i:ℝ)-r i| := by
  classical
  let J (i : ι) := Ico (min (f i) (r i)) (max (f i) (r i))
  have cover : S ⊆ I.biUnion J := by
    intro n hn
    apply Classical.byContradiction; intro hout
    have eq : jumpPrefix I v f n=jumpPrefix I v r n := by
      apply sum_congr rfl; intro i hi
      have h : n ∉ J i := fun e => hout (mem_biUnion.mpr ⟨i,hi,e⟩)
      change n ∉ Ico _ _ at h
      simp only [mem_Ico, min_le_iff, lt_max_iff] at h
      have iff : f i ≤ n ↔ r i ≤ n := by omega
      simp only [iff]
    apply hs n hn; rw [eq,regroup_jumps I v r R hR]
    exact sum_eq_zero (fun a ha => by rw [hz a ha]; split <;> rfl)
  have count : S.card ≤ ∑ i ∈ I, (J i).card := (card_le_card cover).trans card_biUnion_le
  have size (i : ι) : ((J i).card:ℝ) = |(f i:ℝ)-r i| := by
    have size := Int.card_Ico_of_le _ _ (min_le_max : min (f i) (r i) ≤ max (f i) (r i))
    rcases le_total (f i) (r i) with h|h
    · rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr h)]
      simp only [min_eq_left h,max_eq_right h] at size
      dsimp only [J]; rw [min_eq_left h,max_eq_right h]; exact_mod_cast (by omega : ((Ico (f i) (r i)).card:ℤ) = -(f i-r i))
    · rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr h)]
      simp only [min_eq_right h,max_eq_left h] at size
      dsimp only [J]; rw [min_eq_right h,max_eq_left h]; exact_mod_cast size
  simpa only [Nat.cast_sum,size] using (show (S.card:ℝ) ≤ (∑ i ∈ I,(J i).card:ℕ) from by exact_mod_cast count)

end Littlewood
