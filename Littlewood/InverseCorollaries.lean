module

public import Littlewood.InverseTheorem
public import Littlewood.BooleanProgressions

@[expose] public section

/-! Three structural consequences of the power inverse theorem
(Corollary 3.17). -/
noncomputable section
open Finset Real
open scoped symmDiff
namespace Littlewood

/-- Threshold a signed progression sum at one. The new sum is
everywhere zero or one, with at most 3^m terms. -/
theorem threshold_progressions (P : ProgressionSum) (N : ℕ) (hl : ∀ u ∈ P, u.progression.length ≤ N) :
    ∃ (A' : Finset ℤ) (Q : ProgressionSum), admissible N (3^P.length) Q ∧
      (∀ x, indicator A' x=value Q x) ∧ ∀ x, x ∈ A' ↔ 1 ≤ value P x := by
  classical
  let I := (univ : Finset (Fin P.length))
  let d (i : Fin P.length) := (P.get i).progression
  let sign (i : Fin P.length) : ℤ := if (P.get i).positive then 1 else -1
  let ψ (S : Finset (Fin P.length)) : ℤ := if 1 ≤ ∑ i ∈ S, sign i then 1 else 0
  have eq (x : ℤ) : ∑ i ∈ signature I d x, sign i = value P x := by
    have hs : ∑ i : Fin P.length, (P.get i).value x = value P x := Fin.sum_univ_fun_getElem P (fun u => u.value x)
    rw [← hs,signature,sum_filter]
    apply sum_congr rfl; intro i _
    by_cases hi : x ∈ (d i).points <;> simp_all [Term.value,indicator,sign,d]
  obtain ⟨Q,hQ,hterm,hval⟩ := boolean_progression_sum I d ψ 1 (by simp [ψ]) (by intro S _; dsimp [ψ]; split <;> decide)
  let A' := (domain ∅ P).filter (fun x => 1 ≤ value P x)
  have hmem (x) : x ∈ A' ↔ 1 ≤ value P x := by
    refine ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨?_,hx⟩⟩
    by_contra hh
    have zero := value_eq_zero_outside P x (by simpa [domain] using hh)
    omega
  refine ⟨A',Q,⟨by simpa [I] using hQ,?_⟩,?_,hmem⟩
  · intro u hu
    obtain ⟨_,S,_,⟨i,hi⟩,_,hall⟩ := hterm u hu
    have sub : u.progression.points ⊆ (d i).points := fun x hx => (hall x).mp hx i hi
    exact (by simpa only [AP.card_points] using card_le_card sub : u.progression.length ≤ (d i).length).trans (hl _ (List.get_mem ..))
  · intro x; simp only [hval,indicator,hmem,ψ,eq]

theorem inverse_boolean_approximation (gr : PrimeGreenRuzsa) (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ m : ℕ, ∀ A : Finset ℤ, A.Nonempty → fourierL1 A ≤ K*log A.card →
      ∃ (A' : Finset ℤ) (Q : ProgressionSum), ((A ∆ A').card:ℝ) ≤ (A.card:ℝ)^η ∧
        admissible A.card (3^m) Q ∧ ∀ n, value Q n = indicator A' n := by
  obtain ⟨m,_,h⟩ := inverse_power_bound gr K η hK hη hη₁
  refine ⟨m,?_⟩; intro A hA hfit
  obtain ⟨P,hlen,hsize,he,henergy⟩ := h A hA hfit
  obtain ⟨A',Q,ha,hq,hmem⟩ := threshold_progressions P A.card hsize
  have inc : A ∆ A' ⊆ exceptions A P := by
    intro n hn; apply mem_exceptions_iff.mpr
    rcases mem_symmDiff.mp hn with ⟨hin,hout⟩|⟨hin,hout⟩
    · have h := mt (hmem n).mpr hout; simp only [indicator,if_pos hin]; omega
    · have h := (hmem n).mp hin; simp only [indicator,if_neg hout]; omega
  have count : ((A ∆ A').card:ℝ) ≤ (exceptions A P).card := by exact_mod_cast card_le_card inc
  refine ⟨A',Q,count.trans ((by exact_mod_cast he : ((exceptions A P).card:ℝ) ≤ (errorEnergy A P:ℝ)).trans henergy),
    ⟨ha.1.trans (Nat.pow_le_pow_right (by decide) hlen),ha.2⟩,fun n => (hq n).symm⟩

private theorem dense_progression (A : Finset ℤ) (P : ProgressionSum) {m : ℕ} (hm : 0 < m)
    (hlen : P.length ≤ m) (hl : ∀ u ∈ P, u.progression.length ≤ A.card) :
    ∃ p : AP, p.length ≤ A.card ∧ ((A.card:ℝ)-(exceptions A P).card)/m ≤ (A ∩ p.points).card := by
  classical
  let emptyP : AP := ⟨0,1,by decide,0⟩
  let H := insert emptyP (P.map Term.progression).toFinset
  let d (i : Fin P.length) := (P.get i).progression
  let S (i : Fin P.length) := A ∩ (d i).points
  obtain ⟨p,hp,hmax⟩ := H.exists_max_image (fun q => (A ∩ q.points).card) (insert_nonempty ..)
  have hlenp : p.length ≤ A.card := by
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.zero_le _
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h); exact hl u hu
  have cover : A ⊆ exceptions A P ∪ univ.biUnion S := by
    intro x hx
    by_cases he : x ∈ exceptions A P
    · exact mem_union_left _ he
    · have hv : value P x=1 := by simpa [indicator,hx] using (not_ne_iff.mp (mt mem_exceptions_iff.mpr he)).symm
      apply mem_union_right; by_contra hh
      have hzero (i : Fin P.length) : (P.get i).value x=0 := by
        have hn : x ∉ (d i).points := fun h => hh (mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,h⟩⟩)
        simpa [Term.value,indicator,d] using (show (if (P.get i).positive then (1:ℤ) else -1)*(if x ∈ (d i).points then 1 else 0)=0 by simp [hn])
      have h := Fin.sum_univ_fun_getElem P (fun u => u.value x)
      change (∑ i : Fin P.length,(P.get i).value x)=value P x at h
      rw [sum_eq_zero (fun i _ => hzero i),hv] at h
      exact zero_ne_one h
  have sum : (∑ i : Fin P.length, (S i).card) ≤ m*(A ∩ p.points).card := by
    apply (sum_le_sum (fun i _ => hmax (d i) (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩))))).trans
    simpa using Nat.mul_le_mul_right (A ∩ p.points).card hlen
  have count := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left ((card_biUnion_le ..).trans sum) _))
  refine ⟨p,hlenp,(div_le_iff₀ (by exact_mod_cast hm)).mpr ?_⟩
  have hr : (A.card:ℝ) ≤ (exceptions A P).card + (m:ℝ)*(A ∩ p.points).card := by exact_mod_cast count
  linarith [mul_comm (m:ℝ) ((A ∩ p.points).card:ℝ)]

/-- Subset-sum injectivity on the powerset is the definition of
dissociativity used in Corollary 3.17(c). -/
theorem progression_subset_dimension (p : AP) (B : Finset ℤ) (hB : B ⊆ p.points)
    (hinj : Set.InjOn (fun S : Finset ℤ => ∑ x ∈ S, x) (B.powerset : Set (Finset ℤ))) :
    2^B.card ≤ (p.length+1)^3 := by
  classical
  let idx (x : ℤ) := if h : ∃ j ∈ range p.length, p.first+(j:ℤ)*p.step=x then h.choose else 0
  have mem (x) (hx : x ∈ B) : idx x < p.length ∧ p.first+(idx x:ℤ)*p.step=x := by
    have h : ∃ j ∈ range p.length, p.first+(j:ℤ)*p.step=x := mem_image.mp (hB hx)
    dsimp only [idx]; rw [dif_pos h]
    exact ⟨mem_range.mp h.choose_spec.1,h.choose_spec.2⟩
  let f (S : Finset ℤ) := (S.card,∑ x ∈ S, idx x)
  let T := range (p.length+1) ×ˢ range (p.length^2+1)
  have card : B.card ≤ p.length := (card_le_card hB).trans_eq (AP.card_points _)
  have code (S : Finset ℤ) (hS : S ⊆ B) : (∑ x ∈ S,x)= (S.card:ℤ)*p.first+((f S).2:ℤ)*p.step := by
    calc
      _ = ∑ x ∈ S,(p.first+(idx x:ℤ)*p.step) := sum_congr rfl (fun x hx => (mem x (hS hx)).2.symm)
      _ = _ := by simp [f,sum_add_distrib,← sum_mul]
  have count := card_le_card_of_injOn (s := B.powerset) (t := T) f (by
    intro S hS; have hs := mem_powerset.mp hS
    have hc := (card_le_card hs).trans card
    have hsum := sum_le_sum (s := S) (fun x hx => (mem x (hs hx)).1.le)
    have hsum' : (∑ x ∈ S,idx x) ≤ p.length^2 := hsum.trans (by simpa [pow_two] using Nat.mul_le_mul_right p.length hc)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc),mem_range.mpr (Nat.lt_succ_of_le hsum')⟩) (by
    intro S hS U hU he
    apply hinj hS hU
    change (∑ x ∈ S,x) = ∑ x ∈ U,x
    rw [code S (mem_powerset.mp hS),code U (mem_powerset.mp hU)]
    have hcard := congrArg Prod.fst he
    change S.card=U.card at hcard
    rw [he,hcard])
  simp only [card_powerset,T,card_product,card_range] at count
  exact count.trans (by nlinarith [Nat.zero_le (p.length^2)])

theorem inverse_dense_progression (gr : PrimeGreenRuzsa) (K : ℝ) (hK : 0 < K) :
    ∃ m : ℕ, 0 < m ∧ ∀ A : Finset ℤ, A.Nonempty → fourierL1 A ≤ K*log A.card →
      ∃ p : AP, p.length ≤ A.card ∧ ((A.card:ℝ)-sqrt A.card)/m ≤ (A ∩ p.points).card ∧
        ∀ B ⊆ A ∩ p.points, Set.InjOn (fun S : Finset ℤ => ∑ x ∈ S,x) (B.powerset : Set (Finset ℤ)) →
          2^B.card ≤ (A.card+1)^3 := by
  obtain ⟨m,hm,h⟩ := inverse_power_bound gr K (1/2) hK (by norm_num) (by norm_num)
  refine ⟨m,hm,?_⟩; intro A hA hfit
  obtain ⟨P,hlen,hl,hex,he⟩ := h A hA hfit
  obtain ⟨p,hp,hd⟩ := dense_progression A P hm hlen hl
  rw [← sqrt_eq_rpow] at he
  have err := (by exact_mod_cast hex : ((exceptions A P).card:ℝ) ≤ errorEnergy A P).trans he
  refine ⟨p,hp,(div_le_div_of_nonneg_right (sub_le_sub_left err _) (Nat.cast_nonneg _)).trans hd,?_⟩
  intro B hB hi
  exact (progression_subset_dimension p B (hB.trans inter_subset_right) hi).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hp) 3)

end Littlewood
