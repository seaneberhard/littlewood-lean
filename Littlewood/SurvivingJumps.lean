module

public import Littlewood.ClusterScales

@[expose] public section

noncomputable section
open Finset Real
namespace Littlewood

/-- At least two nonzero clusters survive whenever the support is longer
than the total possible displacement of the endpoints at scale y. -/
theorem surviving_jumps {ι : Type*} [Fintype ι] (v f : ι → ℤ) (S : Finset ℤ)
    (hs : ∀ n ∈ S, jumpPrefix univ v f n ≠ 0) (ht : ∑ i,v i=0)
    {y : ℝ} (hy : 0 < y) (hsize : (Fintype.card ι:ℝ)/y < S.card) :
    let H := univ.image f
    let E := clusterError (clusterScales H) y
    ∃ (r : ι → ℤ) (R : Finset ℤ) (l u : ℤ),
      l ∈ R ∧ u ∈ R ∧ l ≠ u ∧
      (∀ a ∈ R, l ≤ a ∧ a ≤ u ∧ jumpMass univ v r a ≠ 0) ∧
      (∀ a ∉ R,jumpMass univ v r a=0) ∧
      (∀ i, |(f i:ℝ)-r i| *y ≤ E^2) ∧
      (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (E^2)⁻¹ ≤ |(a:ℝ)-b| *y) := by
  classical
  intro H E
  obtain ⟨T,hT,cover,sep⟩ := endpoint_net H (inv_nonneg.mpr hy.le)
  have hf (i : ι) : f i ∈ H := mem_image_of_mem _ (mem_univ _)
  choose r hr hw using fun i => cover _ (hf i)
  let z := jumpMass univ v r
  let R := T.filter (fun a => z a ≠ 0)
  have outside (a : ℤ) (ha : a ∉ R) : z a=0 := by
    by_cases h : a ∈ T
    · exact not_ne_iff.mp (fun h' => ha (mem_filter.mpr ⟨h,h'⟩))
    · have none : univ.filter (fun i => r i=a)=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun i hi => h ((mem_filter.mp hi).2 ▸ hr i))
      simp [z,jumpMass,none]
  have hsum : ∑ a ∈ R, z a=0 := by
    rw [sum_filter_of_ne (fun a _ => id)]
    exact (sum_fiberwise_of_maps_to (s := univ) (t := T) (g := r) (fun i _ => hr i) v).trans ht
  have hn : R.Nonempty := by
    apply Classical.byContradiction; intro empty
    have zero (a : ℤ) (_ : a ∈ T) := outside a (fun h => empty ⟨a,h⟩)
    have bd := support_of_vanishing_clusters univ v f r S hs T (fun i _ => hr i) zero
    have bd' := sum_le_sum (s := (univ:Finset ι)) (fun i _ => hw i)
    apply (not_le_of_gt hsize) (bd.trans (bd'.trans_eq (by simp [div_eq_mul_inv])))
  let l := R.min' hn
  let u := R.max' hn
  have hl : l ∈ R := min'_mem ..; have hu : u ∈ R := max'_mem ..
  have range (a : ℤ) (ha : a ∈ R) : l ≤ a ∧ a ≤ u ∧ z a ≠ 0 :=
    ⟨min'_le _ _ ha,le_max' _ _ ha,(mem_filter.mp ha).2⟩
  have hne : l ≠ u := by
    intro e
    have eq : R={l} := by
      ext a; constructor
      · intro ha; exact mem_singleton.mpr (le_antisymm ((range a ha).2.1.trans_eq e.symm) (range a ha).1)
      · intro ha; simpa only [mem_singleton.mp ha] using hl
    rw [eq,sum_singleton] at hsum; exact (range l hl).2.2 hsum
  refine ⟨r,R,l,u,hl,hu,hne,range,outside,?_,?_⟩
  · intro i; by_cases he : f i=r i
    · simp only [he,sub_self,abs_zero,zero_mul]; exact sq_nonneg _
    · apply cluster_close (mul_nonneg (abs_nonneg _) hy.le) _ (clusterError_sq H (hf i) (hT (hr i)) he hy)
      exact (le_div_iff₀ hy).mp (by simpa only [one_div] using hw i)
  · intro a ha b hb hab
    have ha' := (mem_filter.mp ha).1; have hb' := (mem_filter.mp hb).1
    exact cluster_far ((div_lt_iff₀ hy).mp (by simpa only [one_div] using sep a ha' b hb' hab))
      (clusterError_sq H (hT ha') (hT hb') hab hy)

end Littlewood
