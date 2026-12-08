module

public import Littlewood.OneSided

@[expose] public section

/-! At the first integer-energy crossing the last coefficient can be large.
The bound on the sum of moduli keeps this last coefficient separate. -/
noncomputable section
open Finset
namespace Littlewood

theorem norm_int_complex_sq (v : ℤ) : ‖(v:ℂ)‖^2 = (v:ℝ)^2 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem int_mod_le_sq (v : ℤ) : ‖(v:ℂ)‖ ≤ (v:ℝ)^2 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  have h : |v| ≤ v^2 := by
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h]; by_cases h₀ : v = 0
      · simp [h₀]
      · nlinarith [mul_nonneg h (show 0 ≤ v-1 by omega)]
    · rw [abs_of_neg h]; nlinarith [mul_nonneg (show 0 ≤ -v by omega) (show 0 ≤ -v-1 by omega)]
  exact_mod_cast h

theorem prefix_crossing (S : Finset ℤ) (b : ℤ → ℤ) {m : ℤ} {s : ℝ} (hs : 1 ≤ s)
    (hE : s ≤ prefixEnergy S b m) :
    ∃ k ∈ S, k ≤ m ∧ s ≤ prefixEnergy S b k ∧
      (∑ i ∈ freqPrefix S k, ‖(b i:ℂ)‖)^2 ≤ 4*s*prefixEnergy S b k := by
  classical
  let T := freqPrefix S m
  have ht : T.Nonempty := by
    by_contra hz
    have hempty := not_nonempty_iff_eq_empty.mp hz
    change s ≤ ∑ i ∈ T, (b i:ℝ)^2 at hE; rw [hempty,sum_empty] at hE; linarith
  let U := T.filter (fun k => s ≤ prefixEnergy S b k)
  have hnon : U.Nonempty := by
    refine ⟨T.max' ht,mem_filter.mpr ⟨max'_mem _ _,?_⟩⟩
    have he : freqPrefix S (T.max' ht) = T := by
      ext i; constructor
      · intro h; obtain ⟨hi,hle⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hi,hle.trans (mem_filter.mp (max'_mem T ht)).2⟩
      · intro hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,le_max' _ _ hi⟩
    simpa only [prefixEnergy,he,T] using hE
  let k := U.min' hnon
  obtain ⟨hkT,hkE⟩ := mem_filter.mp (U.min'_mem hnon)
  have hkm := (mem_filter.mp hkT).2
  let J := (freqPrefix S k).erase k
  have hJ : (∑ i ∈ J, (b i:ℝ)^2) < s := by
    by_cases hj : J.Nonempty
    · let v := J.max' hj
      have hvJ : v ∈ J := J.max'_mem hj
      obtain ⟨hvne,hv⟩ := mem_erase.mp hvJ
      have hvk : v < k := lt_of_le_of_ne (mem_filter.mp hv).2 hvne
      have he : J = freqPrefix S v := by
        ext i; constructor
        · intro hi; exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hi).2).1,le_max' _ _ hi⟩
        · intro hi; obtain ⟨hi,hiv⟩ := mem_filter.mp hi
          exact mem_erase.mpr ⟨(hiv.trans_lt hvk).ne,mem_filter.mpr ⟨hi,hiv.trans hvk.le⟩⟩
      rw [he]
      by_contra hg
      have hvU : v ∈ U := mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1,hvk.le.trans hkm⟩,le_of_not_gt hg⟩
      exact (not_le_of_gt hvk) (U.min'_le v hvU)
    · rw [not_nonempty_iff_eq_empty.mp hj,sum_empty]; linarith
  have hk : k ∈ freqPrefix S k := mem_filter.mpr ⟨(mem_filter.mp hkT).1,le_rfl⟩
  have hl : (∑ i ∈ freqPrefix S k, ‖(b i:ℂ)‖) ≤ s+‖(b k:ℂ)‖ := by
    rw [← sum_erase_add _ _ hk]; exact add_le_add_left ((sum_le_sum fun i _ => int_mod_le_sq (b i)).trans hJ.le) _
  have hlast : ‖(b k:ℂ)‖^2 ≤ prefixEnergy S b k := by
    rw [norm_int_complex_sq]; exact single_le_sum (fun j _ => sq_nonneg (b j:ℝ)) hk
  refine ⟨k,(mem_filter.mp hkT).1,hkm,hkE,?_⟩
  have h₀ : 0 ≤ (∑ i ∈ freqPrefix S k, ‖(b i:ℂ)‖) := sum_nonneg fun _ _ => norm_nonneg _
  have hh := pow_le_pow_left₀ h₀ hl 2
  have hE₀ : 0 ≤ prefixEnergy S b k := (by linarith : 0 ≤ s).trans hkE
  nlinarith only [hh,sq_nonneg (s-‖(b k:ℂ)‖),hlast,
    mul_le_mul_of_nonneg_left hkE (by linarith : 0 ≤ s),mul_le_mul_of_nonneg_right hs hE₀]

end Littlewood
