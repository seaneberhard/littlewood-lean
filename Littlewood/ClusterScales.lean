module

public import Littlewood.EndpointClusters

@[expose] public section

/-! One scale groups the jumps of a long primitive into well separated
nonzero integer masses. All errors are charged to actual endpoint distances. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

def clusterScales (H : Finset ℤ) : Finset ℝ :=
  insert 1 (((H ×ˢ H).image fun p => |(p.1:ℝ)-p.2|⁻¹).erase 0)

def clusterError (D : Finset ℝ) (y : ℝ) := ∑ d ∈ D, sqrt (min (y/d) (d/y))

theorem clusterScales_pos (H : Finset ℤ) {d : ℝ} (hd : d ∈ clusterScales H) : 0 < d := by
  rcases mem_insert.mp hd with rfl|hd
  · norm_num
  obtain ⟨hne,hi⟩ := mem_erase.mp hd
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  exact lt_of_le_of_ne (inv_nonneg.mpr (abs_nonneg _)) hne.symm

theorem clusterScales_card (H : Finset ℤ) : (clusterScales H).card ≤ H.card^2+1 := by
  apply (card_insert_le ..).trans
  gcongr
  exact (card_le_card (erase_subset ..)).trans (card_image_le.trans (by simp [sq]))

theorem clusterError_pos (H : Finset ℤ) {y : ℝ} (hy : 0<y) : 0 < clusterError (clusterScales H) y := by
  apply lt_of_lt_of_le _ (single_le_sum (fun d (_ : d ∈ clusterScales H) => sqrt_nonneg (min (y/d) (d/y)))
    (mem_insert_self 1 _))
  exact sqrt_pos.mpr (lt_min (div_pos hy one_pos) (div_pos one_pos hy))

theorem clusterError_integral (H : Finset ℤ) (W : Set ℝ) (hW : W ⊆ Set.Ioi 0) :
    (∫ y in W, clusterError (clusterScales H) y/y) ≤ 4*((clusterScales H).card:ℝ) := by
  simpa only [clusterError,sum_div,separationPenalty,id_eq] using
    integral_separation_errors (clusterScales H) id (fun _ hd => clusterScales_pos H hd) W hW

theorem clusterError_sq (H : Finset ℤ) {a b : ℤ} (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b)
    {y : ℝ} (hy : 0 < y) :
    min (|(a:ℝ)-b| *y) (|(a:ℝ)-b| *y)⁻¹ ≤ (clusterError (clusterScales H) y)^2 := by
  let d := |(a:ℝ)-b|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have mem : d⁻¹ ∈ clusterScales H := mem_insert_of_mem (mem_erase.mpr
    ⟨inv_ne_zero hd.ne',mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩)
  let u := min (y/d⁻¹) (d⁻¹/y)
  have hu : 0 ≤ u := le_min (div_nonneg hy.le (inv_nonneg.mpr hd.le)) (div_nonneg (inv_nonneg.mpr hd.le) hy.le)
  have h : sqrt u ≤ clusterError (clusterScales H) y := single_le_sum (fun j _ => sqrt_nonneg (min (y/j) (j/y))) mem
  have h' := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt hu] at h'
  convert h' using 1
  unfold u d; rw [div_inv_eq_mul,mul_comm y,mul_inv_rev,div_eq_mul_inv,mul_comm y⁻¹]

theorem cluster_close {v E : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (h : min v v⁻¹ ≤ E^2) : v ≤ E^2 := by
  by_cases hz : v=0
  · simpa [hz] using sq_nonneg E
  · have hp := lt_of_le_of_ne hv (Ne.symm hz)
    rw [min_eq_left (hv'.trans (one_le_inv_iff₀.mpr ⟨hp,hv'⟩))] at h
    exact h

theorem cluster_far {v E : ℝ} (hv : 1 < v) (h : min v v⁻¹ ≤ E^2) : (E^2)⁻¹ ≤ v := by
  have hp := zero_lt_one.trans hv
  rw [min_eq_right ((inv_le_one_of_one_le₀ hv.le).trans hv.le)] at h
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hp) h

end Littlewood
