module

public import Littlewood.Inverse
public import Littlewood.Compression

@[expose] public section

/-! The counterexample reduction in Lemma 3.2 for exact exponential sums. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Littlewood

def LocalAverage (A : Finset ℤ) (B t : ℝ) (ν : ℕ) : Prop :=
  ∀ x y : ℝ, t/ν ≤ x → x < t → t < y → y ≤ ν*t →
    (∫ s in Icc x y, density A s) ≤ B * (log y - log x)

theorem LocalAverage.shrink {A : Finset ℤ} {B t : ℝ} {m ν : ℕ}
    (h : LocalAverage A B t ν) (ht : 0 ≤ t) (hm : 0 < m) (hmν : m ≤ ν) :
    LocalAverage A B t m := by
  intro x y hx hxt hty hy
  have h₀ : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (m:ℝ) ≤ ν := by exact_mod_cast hmν
  exact h x y ((div_le_div_of_nonneg_left ht h₀ h₁).trans hx) hxt hty
    (hy.trans (mul_le_mul_of_nonneg_right h₁ ht))

theorem errorEnergy_nil (A : Finset ℤ) : errorEnergy A [] = A.card := by
  classical
  simp only [errorEnergy,domain,List.toFinset_nil,Finset.biUnion_empty,Finset.union_empty]
  calc
    _ = ∑ _ ∈ A, (1:ℤ) := by
      apply Finset.sum_congr rfl; intro x hx; simp [indicator,hx,value]
    _ = _ := by simp

private theorem energy_on_exceptions (A : Finset ℤ) (P : ProgressionSum) :
    errorEnergy A P = ∑ x ∈ exceptions A P, (indicator A x-value P x)^2 := by
  rw [exceptions,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · rfl
  · simp [not_ne_iff.mp h]

theorem errorEnergy_congr (A : Finset ℤ) {P Q : ProgressionSum}
    (h : ∀ x, value P x = value Q x) : errorEnergy A P = errorEnergy A Q := by
  have he : exceptions A P = exceptions A Q := by
    ext x; simp only [mem_exceptions_iff,h]
  simp only [energy_on_exceptions,he,h]

theorem compressionCount_mono : Monotone compressionCount := by
  intro a b h
  unfold compressionCount
  gcongr <;> omega

/-- If the squared error is at most |A|, normalize an unrestricted signed sum to
terms of at most |A| points, with a term count depending only on its old count. -/
theorem normalize_approximation (A : Finset ℤ) (ha : A.Nonempty) (P : ProgressionSum)
    {k : ℕ} (hk : P.length ≤ k) (he : errorEnergy A P ≤ (A.card:ℤ)) :
    ∃ Q, admissible A.card (compressionCount k * (2*(k+3))) Q ∧ errorEnergy A Q = errorEnergy A P := by
  let H := A ∪ exceptions A P
  have hsupp (x : ℤ) (hx : value P x ≠ 0) : x ∈ H := by
    by_cases ha : x ∈ A
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ (mem_exceptions_iff.mpr (by simpa [indicator,ha] using Ne.symm hx))
  have hc : (exceptions A P).card ≤ A.card := by exact_mod_cast (exception_count_le_energy A P).trans he
  have hH : H.card ≤ 2*A.card := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨S,⟨hl,hlen⟩,hS⟩ := compress_progressions P H hsupp
  have hN : 1 ≤ A.card := Finset.card_pos.mpr ha
  let m := 2*(k+3)
  have hbound : 2*(H.card+P.length+1) ≤ m*A.card := by
    dsimp [m]; nlinarith only [hH,hk,hN,Nat.mul_le_mul_left k hN]
  obtain ⟨Q,⟨hQ,hterms⟩,hv⟩ := chop_progressions S A.card m (by dsimp [m]; omega)
    (fun t ht => (hlen t ht).trans hbound)
  exact ⟨Q,⟨hQ.trans (Nat.mul_le_mul_right m (hl.trans (compressionCount_mono hk))),hterms⟩,
    errorEnergy_congr A (fun x => (hv x).trans (hS x))⟩

/-- Length-free single-scale reconstruction. The quantifiers and energy bound
are as in Theorem 3.1, with no upper bound on a term's length. -/
def LengthFreeReconstruction : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ ν : ℕ, 2 ≤ ν ∧ ∀ (A : Finset ℤ) (t : ℝ), A.Nonempty →
    (ν : ℝ) ≤ t → LocalAverage A B t ν →
    ∃ P : ProgressionSum, P.length ≤ ν ∧ (errorEnergy A P : ℝ) ≤ ν*t

theorem reconstruction_iff_lengthFree : OneScaleReconstruction ↔ LengthFreeReconstruction := by
  constructor
  · intro h B hB
    obtain ⟨n,hn,h⟩ := h B hB
    refine ⟨n,hn,fun A t ha ht hloc => ?_⟩
    obtain ⟨P,hp,he⟩ := h A t ha ht hloc
    exact ⟨P,hp.1,he⟩
  · intro h B hB
    obtain ⟨n,hn,h⟩ := h B hB
    let ν := max n (compressionCount n * (2*(n+3)))
    have hν : n ≤ ν := le_max_left _ _
    refine ⟨ν,hn.trans hν,fun A t ha ht hloc => ?_⟩
    have hcast : (n:ℝ) ≤ ν := by exact_mod_cast hν
    have ht₀ : 0 ≤ t := (Nat.cast_nonneg ν).trans ht
    by_cases hs : (A.card:ℝ) ≤ ν*t
    · exact ⟨[],⟨Nat.zero_le _,by simp⟩,by simpa [errorEnergy_nil] using hs⟩
    obtain ⟨P,hp,he⟩ := h A t ha (hcast.trans ht)
      (LocalAverage.shrink hloc ht₀ (by omega) hν)
    have he' := he.trans (mul_le_mul_of_nonneg_right hcast ht₀)
    have heA : errorEnergy A P ≤ (A.card:ℤ) := by exact_mod_cast he'.trans (le_of_not_ge hs)
    obtain ⟨Q,⟨hq,hterms⟩,eq⟩ := normalize_approximation A ha P hp heA
    exact ⟨Q,⟨hq.trans (le_max_right _ _),hterms⟩,by simpa [eq] using he'⟩

/-- The contradiction sequence for Lemma 3.2. Every bounded number of
unrestricted terms with error O(t) eventually fails simultaneously. -/
theorem counterexamples_of_not_reconstruction (h : ¬ OneScaleReconstruction) :
    ∃ (B : ℝ) (A : ℕ → Finset ℤ) (t : ℕ → ℝ), 1 ≤ B ∧
      (∀ n, (A n).Nonempty ∧ (n+2:ℕ) ≤ t n ∧ LocalAverage (A n) B (t n) (n+2) ∧
        ((n+2:ℕ):ℝ)*t n < (A n).card) ∧
      Tendsto t atTop atTop ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ∀ P : ProgressionSum, P.length ≤ k →
        (k:ℝ)*t n < errorEnergy (A n) P := by
  have hn := mt reconstruction_iff_lengthFree.mpr h
  unfold LengthFreeReconstruction at hn
  push_neg at hn
  obtain ⟨B,hB,h⟩ := hn
  choose A t ha ht hl bad using fun n : ℕ => h (n+2) (by omega)
  refine ⟨B,A,t,hB,fun n => ⟨ha n,ht n,hl n,?_⟩,?_,?_⟩
  · have hh := bad n [] (by simp)
    simpa [errorEnergy_nil] using hh
  · apply tendsto_atTop_atTop.mpr
    intro r
    obtain ⟨k,hk⟩ := exists_nat_ge r
    exact ⟨k,fun n hn => hk.trans ((show (k:ℝ) ≤ (n+2:ℕ) by exact_mod_cast (show k ≤ n+2 by omega)).trans (ht n))⟩
  · intro k
    filter_upwards [eventually_ge_atTop k] with n hn P hp
    have hnon : 0 ≤ t n := (Nat.cast_nonneg (n+2)).trans (ht n)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n+2 by omega)) hnon).trans_lt
      (bad n P (by omega))

end Littlewood
