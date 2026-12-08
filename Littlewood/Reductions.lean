module

public import Littlewood.Basic

@[expose] public section

/-! The logical routes to the inverse and asymptotic strong conjectures.
The two deep estimates used here are named propositions passed as arguments. -/
noncomputable section
open Filter Real MeasureTheory Set
open scoped Topology
namespace Littlewood

/-- Theorem 3.15, in its squared-error form. -/
def PowerInverse : Prop :=
  ∀ K : ℝ, 0 < K → ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ m : ℕ,
    ∀ A : Finset ℤ, A.Nonempty → fourierL1 A ≤ K * log A.card →
      ∃ P : ProgressionSum, admissible A.card m P ∧ (errorEnergy A P : ℝ) ≤ (A.card : ℝ)^η

/-- The part of Proposition 2.27 used for the asymptotic conjecture, with
f equal to the exponential sum. Dropping the nonnegative stability term
weakens the hypothesis required by the reduction. -/
def ProgressionLower : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ (A : Finset ℤ) (P : ProgressionSum) (t : ℝ),
    A.Nonempty → P.length ≤ m → 1 ≤ t → (errorEnergy A P : ℝ) ≤ t →
    sharpConstant * log ((A.card : ℝ) / t) - C ≤ fourierL1 A

/-- Uniform epsilon formulation of Conjecture 1.1. -/
def StrongAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ A.card →
    (sharpConstant - ε) * log A.card ≤ fourierL1 A

/-- Uniform little-o formulation of Conjecture 1.2. The number of terms is
chosen before the relative error, so it depends only on K. -/
def InverseLittleO : Prop :=
  ∀ K : ℝ, 0 < K → ∃ m : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ A : Finset ℤ, N₀ ≤ A.card → fourierL1 A ≤ K * log A.card →
    ∃ P : ProgressionSum, admissible A.card m P ∧
      ((exceptions A P).card : ℝ) ≤ δ * A.card

theorem inverseLittleO_of_powerInverse (h : PowerInverse) : InverseLittleO := by
  intro K hK
  obtain ⟨m, hm⟩ := h K hK (1 / 2) (by norm_num) (by norm_num)
  refine ⟨m, ?_⟩
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 / δ)^2)
  refine ⟨max 1 n, ?_⟩
  intro A hA hsmall
  have hN : 1 ≤ A.card := (le_max_left _ _).trans hA
  have hR : (1 / δ)^2 ≤ (A.card : ℝ) := hn.trans (by exact_mod_cast (le_max_right 1 n).trans hA)
  obtain ⟨P, hP, he⟩ := hm A (Finset.card_pos.mp (by omega)) hsmall
  refine ⟨P, hP, ?_⟩
  have bound : ((exceptions A P).card : ℝ) ≤ (errorEnergy A P : ℝ) := by
    exact_mod_cast exception_count_le_energy A P
  apply bound.trans (he.trans ?_)
  rw [← Real.sqrt_eq_rpow]
  have hnδ : 1 / δ ≤ √(A.card : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr hR
  have hprod : 1 ≤ √(A.card : ℝ) * δ := (div_le_iff₀ hδ).mp hnδ
  have hh := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (A.card : ℝ))
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ A.card)]

/-- Direct deduction of the sharp leading term. The constants depending on
η are absorbed only after η has been fixed. -/
theorem strong_of_powerInverse_and_progressionLower
    (hinv : PowerInverse) (hlower : ProgressionLower) : StrongAsymptotic := by
  intro ε hε
  let c := sharpConstant
  have hc : 0 < c := sharpConstant_pos
  let η := min 1 (ε / (2*c))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hcη : c*η ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*c)).mp (min_le_right 1 (ε / (2*c)))
    dsimp [η]; linarith
  obtain ⟨m, hm⟩ := hinv c hc η hη hη1
  obtain ⟨C, hC⟩ := hlower m
  obtain ⟨n, hn⟩ := exists_nat_ge (exp (2*C/ε))
  refine ⟨max 1 n, ?_⟩
  intro A hA
  have hN : 1 ≤ A.card := (le_max_left _ _).trans hA
  have hRN : (1 : ℝ) ≤ A.card := by exact_mod_cast hN
  have hpos : (0 : ℝ) < A.card := by linarith
  have hlog := log_nonneg hRN
  change (c - ε) * log A.card ≤ _
  by_cases hs : fourierL1 A ≤ c * log A.card
  · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P, hp, herr⟩ := hm A hne hs
    have ht := Real.one_le_rpow hRN hη.le
    have h := hC A P ((A.card : ℝ)^η) hne hp.1 ht herr
    rw [log_div hpos.ne' (rpow_pos_of_pos hpos η).ne', log_rpow hpos] at h
    have hexp : exp (2*C/ε) ≤ A.card := hn.trans (by exact_mod_cast (le_max_right 1 n).trans hA)
    have hthreshold := (div_le_iff₀ hε).mp ((Real.le_log_iff_exp_le hpos).mpr hexp)
    change c * _ - C ≤ _ at h
    nlinarith [mul_le_mul_of_nonneg_right hcη hlog]
  · exact (mul_le_mul_of_nonneg_right (by linarith : c-ε ≤ c) hlog).trans (le_of_not_ge hs)

end Littlewood
