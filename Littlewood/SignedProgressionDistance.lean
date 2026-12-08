module

public import Littlewood.ProgressionStability
public import Littlewood.PeriodicRigidity

@[expose] public section

/-! The positive sites of a signed or alternating progression form an
ordinary progression. This relates the two distances in Definition 2.23. -/
noncomputable section
open Finset
open scoped symmDiff
namespace Littlewood

private theorem alternating_slice (p : AP) (b : ℕ) :
    ∃ Q : AP,∀ x : ℤ,x ∈ Q.points ↔ x ∈ p.points ∧ ((x-p.first)/(p.step:ℤ)).toNat%2=b%2 := by
  let d := p.step
  let Q := AP.segment (2*d) (Nat.mul_pos (by decide) p.step_pos) (p.first+b*d) p.first p.stop
  have d₀ : (d:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  refine ⟨Q,fun x => ?_⟩
  rw [AP.mem_segment]
  by_cases hx : x ∈ p.points
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have bnd := (p.mem_points _).mp hx
    simp only [hx,true_and,bnd.1,bnd.2.1,add_sub_cancel_left]
    change (↑(2*d):ℤ) ∣ p.first+j*d-(p.first+b*d) ↔ ((j*(d:ℤ))/(d:ℤ)).toNat%2=b%2
    rw [Int.mul_ediv_cancel _ d₀,Int.toNat_natCast,Nat.cast_mul,Nat.cast_ofNat,
      show p.first+j*d-(p.first+b*d)=((j:ℤ)-b)*d by ring,Int.mul_dvd_mul_iff_right d₀,← Int.modEq_iff_dvd]
    change (b:ℤ) ≡ (j:ℤ) [ZMOD ((2:ℕ):ℤ)] ↔ j%2=b%2
    rw [Int.natCast_modEq_iff]; exact eq_comm
  · simp only [hx,false_and,iff_false]; rintro ⟨hl,hr,k,hk⟩
    apply hx; apply (p.mem_points x).mpr; refine ⟨hl,hr,⟨(b:ℤ)+2*k,?_⟩⟩
    change x-(p.first+b*(d:ℤ))=↑(2*d)*k at hk; push_cast at hk
    change x-p.first=(d:ℤ)*(b+2*k); linear_combination hk

theorem modulated_positive_progression (p : AP) (ε u : ℤ) (he : |ε|=1) (hu : |u|=1) :
    ∃ Q : AP,∀ x : ℤ,x ∈ Q.points ↔ p.modulated ε u x=1 := by
  have split (n : ℤ) (hn : |n|=1) : n=1 ∨ n= -1 := by
    rcases le_total 0 n with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hn)
    · right; rw [abs_of_nonpos h] at hn; omega
  rcases split u hu with rfl|rfl
  · rcases split ε he with rfl|rfl
    · exact ⟨p,fun x => by by_cases h : x ∈ p.points <;> simp [AP.modulated,h]⟩
    · refine ⟨⟨0,1,by decide,0⟩,fun x => ?_⟩; have z : (AP.mk 0 1 (by decide) 0).points=∅ := by simp [AP.points]
      rw [z]; by_cases h : x ∈ p.points <;> simp [AP.modulated,h]
  · let b : ℕ := if ε=1 then 0 else 1
    obtain ⟨Q,hQ⟩ := alternating_slice p b
    refine ⟨Q,fun x => ?_⟩; rw [hQ]
    by_cases h : x ∈ p.points
    · rw [AP.modulated,if_pos h,and_iff_right h,neg_one_pow_eq_ite]; simp only [Nat.even_iff]
      rcases split ε he with rfl|rfl <;> dsimp only [b] <;> split_ifs <;> norm_num at * <;> omega
    · simp [h,AP.modulated]

theorem distance_le_modulated_error (A : Finset ℤ) (p : AP) (ε u : ℤ) (he : |ε|=1) (hu : |u|=1) :
    (progressionDistance A:ℤ) ≤ ∑ x ∈ A ∪ p.points,(indicator A x-p.modulated ε u x)^2 := by
  obtain ⟨Q,hQ⟩ := modulated_positive_progression p ε u he hu
  have subset : A ∆ Q.points ⊆ A ∪ p.points := by
    intro x hx; rcases mem_symmDiff.mp hx with h|h
    · exact mem_union_left _ h.1
    · apply mem_union_right; by_contra hn; simpa [AP.modulated,hn] using (hQ x).mp h.1
  have row (x : ℤ) (hx : x ∈ A ∆ Q.points) : (1:ℤ) ≤ (indicator A x-p.modulated ε u x)^2 := by
    change (0:ℤ)+1 ≤ _; apply Int.add_one_le_iff.mpr; apply sq_pos_of_ne_zero; apply sub_ne_zero.mpr
    rcases mem_symmDiff.mp hx with h|h
    · rw [indicator,if_pos h.1]; exact Ne.symm (mt (hQ x).mpr h.2)
    · rw [indicator,if_neg h.2,(hQ x).mp h.1]; decide
  calc
    _ ≤ ((A ∆ Q.points).card:ℤ) := by exact_mod_cast progressionDistance_le A Q
    _ = ∑ _x ∈ A ∆ Q.points,(1:ℤ) := by simp
    _ ≤ ∑ x ∈ A ∆ Q.points,(indicator A x-p.modulated ε u x)^2 := sum_le_sum row
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun x _ _ => sq_nonneg _)

end Littlewood
