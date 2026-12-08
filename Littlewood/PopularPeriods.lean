module

public import Littlewood.SmallShiftEnergy

@[expose] public section

/-! The large-support branch of Lemma 2.19 starts with a cardinality bound
for repeated differences of approximate periods. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

def lostPoints (U : Finset ℤ) (s : ℤ) := U.filter (fun j => j-s ∉ U)
def keptPoints (U : Finset ℤ) (s : ℤ) := U.filter (fun j => j-s ∈ U)

private theorem kept_add_lost (U : Finset ℤ) (s : ℤ) :
    (keptPoints U s).card+(lostPoints U s).card = U.card :=
  U.filter_card_add_filter_neg_card_eq_card _

theorem lostPoints_neg (U : Finset ℤ) (s : ℤ) : (lostPoints U (-s)).card = (lostPoints U s).card := by
  have e : (keptPoints U (-s)).card = (keptPoints U s).card := by
    apply Finset.card_bij' (fun j _ => j+s) (fun j _ => j-s)
    · intro j hj; obtain ⟨hj,h⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨by simpa using h,by simpa using hj⟩
    · intro j hj; obtain ⟨hj,h⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨h,by simpa using hj⟩
    · intro; simp
    · intro; simp
  have := kept_add_lost U s; have := kept_add_lost U (-s); omega

theorem lostPoints_add (U : Finset ℤ) (s t : ℤ) :
    (lostPoints U (s+t)).card ≤ (lostPoints U s).card+(lostPoints U t).card := by
  have sub : lostPoints U (s+t) ⊆ lostPoints U s ∪ (lostPoints U t).image (·+s) := by
    intro x hx; obtain ⟨hu,hn⟩ := mem_filter.mp hx
    by_cases h : x-s ∈ U
    · apply mem_union_right; apply mem_image.mpr
      exact ⟨x-s,mem_filter.mpr ⟨h,by simpa [sub_add_eq_sub_sub] using hn⟩,by simp⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem lostPoints_le_difference {v : ℤ → ℤ} {U : Finset ℤ} (hu : ∀ j, j ∈ U ↔ v j ≠ 0) (s : ℤ) :
    ((lostPoints U s).card:ℝ) ≤ ∑ j ∈ U ∪ U.image (·+s), ((difference s v j:ℤ):ℝ)^2 := by
  calc
    _ = ∑ _j ∈ lostPoints U s, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ lostPoints U s, ((difference s v j:ℤ):ℝ)^2 := by
      apply sum_le_sum; intro j hj; obtain ⟨hj,hout⟩ := mem_filter.mp hj
      have hz : v (j-s) = 0 := not_ne_iff.mp (fun h => hout ((hu _).mpr h))
      have hn := (hu j).mp hj
      simp only [difference,hz,sub_zero]
      exact_mod_cast (show (1:ℤ) ≤ (v j)^2 by have hh := sq_pos_of_ne_zero hn; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans (subset_union_left ..)) (fun _ _ _ => sq_nonneg _)

private theorem total_kept (U X : Finset ℤ) : ∑ x ∈ X, (keptPoints U x).card ≤ U.card^2 := by
  have e (x : ℤ) : (keptPoints U x).card = ∑ j ∈ U, if j-x ∈ U then 1 else 0 := by
    simp [keptPoints,← Finset.sum_filter]
  simp_rw [e]; rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ U, U.card := by
      apply sum_le_sum; intro j _
      rw [← sum_filter]; simp only [sum_const,smul_eq_mul,mul_one]
      exact card_le_card_of_injOn (fun x => j-x) (fun x hx => (mem_filter.mp hx).2)
        (fun _ _ _ _ he => by dsimp at he; omega)
    _ = _ := by simp [sq]

theorem large_support_sumset_bound {v : ℤ → ℤ} (U S : Finset ℤ) (hu : ∀ j, j ∈ U ↔ v j ≠ 0)
    {D : ℝ} (hper : ∀ s ∈ S, (∑ j ∈ U ∪ U.image (·+s), ((difference s v j:ℤ):ℝ)^2) ≤ D)
    (b : ℕ) (hsize : 4*b*D ≤ U.card) (hn : U.Nonempty) :
    (b • (S-S)).card ≤ 2*U.card := by
  have loss : ∀ s ∈ S, ((lostPoints U s).card:ℝ) ≤ D := fun s hs => (lostPoints_le_difference hu s).trans (hper s hs)
  have step (x : ℤ) (hx : x ∈ S-S) : ((lostPoints U x).card:ℝ) ≤ 2*D := by
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hx
    have h := lostPoints_add U s (-t)
    rw [← sub_eq_add_neg,lostPoints_neg] at h
    have hc : ((lostPoints U (s-t)).card:ℝ) ≤ (lostPoints U s).card + ((lostPoints U t).card:ℝ) := by exact_mod_cast h
    linarith only [hc,loss s hs,loss t ht]
  have iter (k : ℕ) : ∀ x ∈ k • (S-S), ((lostPoints U x).card:ℝ) ≤ k*(2*D) := by
    induction k with
    | zero => intro x hx; have : x = 0 := by simpa using hx
              subst x; have he : lostPoints U 0 = ∅ := by ext j; simp [lostPoints]
              simp [he]
    | succ k ih =>
      rw [succ_nsmul]; intro x hx; obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
      have hadd : ((lostPoints U (y+z)).card:ℝ) ≤ (lostPoints U y).card+((lostPoints U z).card:ℝ) := by exact_mod_cast lostPoints_add U y z
      push_cast; linarith only [ih y hy,step z hz,hadd]
  let X := b • (S-S)
  have hit (x : ℤ) (hx : x ∈ X) : U.card ≤ 2*(keptPoints U x).card := by
    have he : ((keptPoints U x).card:ℝ)+(lostPoints U x).card = U.card := by exact_mod_cast kept_add_lost U x
    exact_mod_cast (show (U.card:ℝ) ≤ 2*(keptPoints U x).card by linarith only [iter b x hx,he,hsize])
  have hh := sum_le_sum hit
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hres := hh.trans (Nat.mul_le_mul_left 2 (total_kept U X))
  apply (Nat.mul_le_mul_right_iff (card_pos.mpr hn)).mp
  simpa [X,sq,Nat.mul_assoc] using hres

end Littlewood
