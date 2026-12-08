module

public import Littlewood.IntegerRuns

@[expose] public section

/-! Common-offset rounding in the deterministic induction of Lemma 2.20.
For integer numerators and a common denominator H, averaging over H
offsets preserves total variation exactly after rescaling by H. -/
noncomputable section
open Finset
namespace Littlewood

theorem sum_shifted_floor (H : ℕ) (hH : 0 < H) (z : ℤ) :
    (∑ u ∈ range H, (z+(u:ℤ))/H) = z := by
  let F (n : ℤ) := ∑ u ∈ range H, (n+(u:ℤ))/H
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  have step (n : ℤ) : F (n+1) = F n + 1 := by
    have h := sum_range_succ' (fun u : ℕ => (n+(u:ℤ))/H) H
    rw [sum_range_succ] at h
    simp only [Nat.cast_succ,Nat.cast_zero,add_zero,show ∀ u : ℤ, n+(u+1) = n+1+u by intro; ring] at h
    have hn : (n+(H:ℤ))/H = n/H+1 := by simpa using Int.add_mul_ediv_right n 1 hp.ne'
    dsimp [F]; omega
  change F z = z
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · apply sum_eq_zero; intro u hu
    rw [zero_add]; exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast mem_range.mp hu)
  · intro n _ ih; rw [step,ih]
  · intro n _ ih; have h := step (n-1); rw [sub_add_cancel] at h; omega

theorem sum_quantized_jumps (H : ℕ) (hH : 0 < H) (z w : ℤ) :
    (∑ u ∈ range H, ((z+(u:ℤ))/H-(w+u)/H).natAbs) = (z-w).natAbs := by
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  have aux (z w : ℤ) (h : w ≤ z) :
      (∑ u ∈ range H, |(z+(u:ℤ))/H-(w+u)/H|) = |z-w| := by
    have hz (u : ℕ) := Int.ediv_le_ediv hp (add_le_add_left h (u:ℤ))
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hz _)),sum_sub_distrib,sum_shifted_floor H hH,abs_of_nonneg (sub_nonneg.mpr h)]
  apply Int.natCast_inj.mp
  push_cast
  rcases le_total w z with h|h
  · exact aux z w h
  · simpa only [abs_sub_comm] using aux w z h

def quantizeCoeff (a : Coefficients) (H u : ℕ) (hu : u < H) : Coefficients :=
  a.mapRange (fun z => (z+(u:ℤ))/H) (by simp only [zero_add]; exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hu))

/-- Each offset in the finite average is admissible. For the remaining
indices a zero coefficient is convenient under finite sums. -/
def quantizedAt (a : Coefficients) (H u : ℕ) := if h : u < H then quantizeCoeff a H u h else 0

theorem total_quantized_variation (a : Coefficients) (s : ℤ) {H : ℕ} (hH : 0 < H) :
    ∑ u ∈ range H, coeffVariation (coeffDiff s (quantizedAt a H u)) = coeffVariation (coeffDiff s a) := by
  let d := coeffDiff s a
  let J (u : ℕ) := coeffDiff s (quantizedAt a H u)
  have eq (u : ℕ) (hu : u ∈ range H) (x : ℤ) :
      J u x = (a x+u)/H-(a (x-s)+u)/H := by simp [J,quantizedAt,mem_range.mp hu,quantizeCoeff,difference]
  have hs (u : ℕ) (hu : u ∈ range H) : (J u).support ⊆ d.support := by
    intro x hx; apply Classical.byContradiction; intro h
    have he : a x = a (x-s) := by
      have hz := Finsupp.notMem_support_iff.mp h
      change coeffDiff s a x = 0 at hz; apply sub_eq_zero.mp; simpa only [coeffDiff_apply,difference] using hz
    exact Finsupp.mem_support_iff.mp hx (by simp [eq u hu,he])
  have ex (u : ℕ) (hu : u ∈ range H) : coeffVariation (J u) = ∑ x ∈ d.support, (J u x).natAbs := by
    exact sum_subset (hs u hu) (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])
  change (∑ u ∈ range H, coeffVariation (J u)) = _
  rw [sum_congr rfl ex,sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_congr rfl (fun u hu => congrArg Int.natAbs (eq u hu x)),sum_quantized_jumps H hH]
  simp only [coeffDiff_apply,difference]

theorem quantized_error {H u : ℕ} (hu : u < H) (z : ℤ) :
    |((H:ℤ)*((z+u)/H)-z)| < H := by
  have hp : 0 < (H:ℤ) := by exact_mod_cast (show 0 < H by omega)
  have he := Int.mul_ediv_add_emod (z+(u:ℤ)) H
  have h₁ := Int.emod_nonneg (z+(u:ℤ)) hp.ne'
  have h₂ := Int.emod_lt_of_pos (z+(u:ℤ)) hp
  rw [abs_lt]; omega

/-- One offset for all components. Term counts add across the different
lattices while the approximation error is pointwise for every component. -/
theorem simultaneous_quantization {ι : Type*} (I : Finset ι) (a : ι → Coefficients) (q : ι → ℕ)
    (hq : ∀ i ∈ I, 0 < q i) {H : ℕ} (hH : 0 < H) :
    ∃ P : ι → ProgressionSum,
      H*(∑ i ∈ I, (P i).length) ≤ ∑ i ∈ I, coeffVariation (coeffDiff (q i) (a i)) ∧
      (∀ i ∈ I, ∀ p ∈ P i, p.progression.step = q i) ∧
      ∀ i ∈ I, ∀ x, |(H:ℤ)*value (P i) x-a i x| < H := by
  classical
  let cost (u : ℕ) := ∑ i ∈ I, coeffVariation (coeffDiff (q i) (quantizedAt (a i) H u))
  obtain ⟨u,hu,hm⟩ := (range H).exists_min_image cost ⟨0,mem_range.mpr hH⟩
  have h := sum_le_sum hm
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  change H*cost u ≤ ∑ v ∈ range H, ∑ i ∈ I, _ at h
  rw [sum_comm] at h; simp_rw [total_quantized_variation _ _ hH] at h
  choose P hP using fun i : {i // i ∈ I} => integer_run_representation (quantizedAt (a i) H u) (q i) (hq i i.property)
  let P' (i : ι) := if hi : i ∈ I then P ⟨i,hi⟩ else []
  refine ⟨P',?_,?_,?_⟩
  · have e : (∑ i ∈ I, (P' i).length) = cost u := sum_congr rfl (fun i hi => by simpa [P',hi] using (hP ⟨i,hi⟩).1)
    rw [e]; exact h
  · intro i hi; simpa [P',hi] using (hP ⟨i,hi⟩).2.1
  · intro i hi x; simp only [P',dif_pos hi,(hP ⟨i,hi⟩).2.2,quantizedAt,dif_pos (mem_range.mp hu),quantizeCoeff,Finsupp.mapRange_apply]
    exact quantized_error (mem_range.mp hu) _

end Littlewood
