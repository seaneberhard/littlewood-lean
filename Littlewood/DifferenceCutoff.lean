module

public import Littlewood.HeavyClass
public import Littlewood.Spectrum

@[expose] public section

/-! The first cutoff of the iterated difference in Lemma 3.13. -/
noncomputable section
open Finset
namespace Littlewood

theorem differences_abs_le (A : Finset ℤ) (H : List ℤ) (n : ℤ) :
    |differences H (indicator A) n| ≤ (2:ℤ)^H.length := by
  induction H generalizing n with
  | nil => by_cases h : n ∈ A <;> simp [differences,indicator,h]
  | cons j H ih =>
    apply (abs_sub _ _).trans
    simpa [pow_succ,mul_two] using add_le_add (ih n) (ih (n-j))

theorem first_difference_cutoff (A : Finset ℤ) (H : List ℤ) {t : ℝ}
    (ht : (4:ℝ)^H.length ≤ t)
    (htotal : t < ∑ i ∈ diffFrequencies A H, ((differences H (indicator A) i:ℤ):ℝ)^2) :
    ∃ (m : ℤ) (X : Finset ℤ),
      (∀ n, n ∈ X ↔ n ≤ m ∧ differences H (indicator A) n ≠ 0) ∧
      (∀ n : ℤ, n < m → prefixEnergy (diffFrequencies A H) (differences H (indicator A)) n ≤ t) ∧
      t < prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m ∧
      prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m ≤ 2*t ∧
      (∑ n ∈ X, ((differences H (indicator A) n:ℤ):ℝ)^2) = prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m ∧
      (X.card:ℝ) ≤ 2*t := by
  classical
  let S := diffFrequencies A H
  let b := differences H (indicator A)
  have ht₀ : 0 ≤ t := (by positivity : (0:ℝ) ≤ 4^H.length).trans ht
  have hs : S.Nonempty := by
    by_contra hn
    change t < ∑ i ∈ S, (b i:ℝ)^2 at htotal
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at htotal
    linarith
  let V := S.filter (fun n => t < prefixEnergy S b n)
  have hv : V.Nonempty := by
    refine ⟨S.max' hs,mem_filter.mpr ⟨max'_mem _ _,?_⟩⟩
    have htop : freqPrefix S (S.max' hs) = S := filter_eq_self.mpr (fun i hi => le_max' S i hi)
    rwa [prefixEnergy,htop]
  let m := V.min' hv
  obtain ⟨hm,hen⟩ := mem_filter.mp (V.min'_mem hv)
  have hprev (n : ℤ) (hn : n < m) : prefixEnergy S b n ≤ t := by
    let U := freqPrefix S n
    by_cases hu : U.Nonempty
    · let k := U.max' hu
      obtain ⟨hks,hkn⟩ := mem_filter.mp (U.max'_mem hu)
      have he : freqPrefix S k = U := by
        ext j; constructor
        · intro h; exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hkn⟩
        · intro h; exact mem_filter.mpr ⟨(mem_filter.mp h).1,le_max' _ _ h⟩
      apply le_of_not_gt; intro h
      have hkv : k ∈ V := mem_filter.mpr ⟨hks,by simpa only [prefixEnergy,he,U] using h⟩
      exact (not_lt_of_ge (V.min'_le k hkv)) (hkn.trans_lt hn)
    · change (∑ j ∈ U, (b j:ℝ)^2) ≤ t; rwa [not_nonempty_iff_eq_empty.mp hu,sum_empty]
  have hff : freqPrefix S m = insert m (freqPrefix S (m-1)) := by
    ext n; simp only [freqPrefix,mem_filter,mem_insert]
    constructor
    · rintro ⟨hn,h⟩; by_cases he : n = m
      · exact Or.inl he
      · exact Or.inr ⟨hn,by omega⟩
    · rintro (rfl | ⟨hn,h⟩)
      · exact ⟨hm,le_rfl⟩
      · exact ⟨hn,by omega⟩
  have hmax : (b m:ℝ)^2 ≤ (4:ℝ)^H.length := by
    have h : |(b m:ℝ)| ≤ (2:ℝ)^H.length := by exact_mod_cast differences_abs_le A H m
    calc
      _ = |(b m:ℝ)|^2 := (sq_abs _).symm
      _ ≤ ((2:ℝ)^H.length)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ((2:ℝ)^2)^H.length := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = _ := by norm_num
  have h₂ : prefixEnergy S b m ≤ 2*t := by
    have hne : m ∉ freqPrefix S (m-1) := by simp [freqPrefix]
    change (∑ i ∈ freqPrefix S m, (b i:ℝ)^2) ≤ _
    rw [hff,sum_insert hne]
    change (b m:ℝ)^2+prefixEnergy S b (m-1) ≤ _
    linarith [hprev (m-1) (by omega)]
  let X := (freqPrefix S m).filter (fun n => b n ≠ 0)
  have he : (∑ n ∈ X, (b n:ℝ)^2) = prefixEnergy S b m :=
    sum_subset (filter_subset ..) (fun i hi hn => by
      have hz : b i = 0 := by apply not_ne_iff.mp; intro h; exact hn (mem_filter.mpr ⟨hi,h⟩)
      simp [hz])
  refine ⟨m,X,?_,hprev,hen,h₂,he,?_⟩
  · intro n
    constructor
    · intro h; exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
    · rintro ⟨hn,hb⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨by apply Classical.byContradiction; intro h; exact hb (diff_zero_outside A H h),hn⟩,hb⟩
  · apply le_trans _ (he.le.trans h₂)
    have h := sum_le_sum (s := X) (f := fun _ => (1:ℝ)) (g := fun n => (b n:ℝ)^2) fun n hn => by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (one_le_norm_int (mem_filter.mp hn).2) 2
      simpa [norm_int_complex_sq] using H
    simpa using h

end Littlewood
