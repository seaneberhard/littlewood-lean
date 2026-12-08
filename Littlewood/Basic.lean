module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Basic objects for the Littlewood problem on the integers. The torus integral
is over the fundamental domain [0,1] with Lebesgue measure. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace Littlewood

def fourierSum (A : Finset ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ A, Complex.exp (((-2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)

def fourierL1 (A : Finset ℤ) : ℝ :=
  ∫ x in Ioc (0 : ℝ) 1, ‖fourierSum A x‖

def sharpConstant : ℝ := 4 / Real.pi ^ 2

theorem sharpConstant_pos : 0 < sharpConstant := by
  unfold sharpConstant
  positivity

structure AP where
  first : ℤ
  step : ℕ
  step_pos : 0 < step
  length : ℕ

def AP.points (p : AP) : Finset ℤ :=
  (Finset.range p.length).image (fun j : ℕ => p.first + (j : ℤ) * p.step)

theorem AP.card_points (p : AP) : p.points.card = p.length := by
  unfold AP.points
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have hd : (p.step : ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  have he : (i : ℤ) * p.step = (j : ℤ) * p.step := by simpa using h
  exact_mod_cast (mul_right_cancel₀ hd he)

structure Term where
  positive : Bool
  progression : AP

abbrev ProgressionSum := List Term

def indicator (A : Finset ℤ) (n : ℤ) : ℤ := if n ∈ A then 1 else 0

def Term.value (p : Term) (n : ℤ) : ℤ :=
  (if p.positive then 1 else -1) * indicator p.progression.points n

def value (P : ProgressionSum) (n : ℤ) : ℤ := (P.map (fun p => p.value n)).sum

def domain (A : Finset ℤ) (P : ProgressionSum) : Finset ℤ :=
  by
    classical
    exact A ∪ P.toFinset.biUnion (fun p => p.progression.points)

def exceptions (A : Finset ℤ) (P : ProgressionSum) : Finset ℤ :=
  (domain A P).filter fun n => indicator A n ≠ value P n

def errorEnergy (A : Finset ℤ) (P : ProgressionSum) : ℤ :=
  ∑ n ∈ domain A P, (indicator A n - value P n)^2

def admissible (N m : ℕ) (P : ProgressionSum) : Prop :=
  P.length ≤ m ∧ ∀ p ∈ P, p.progression.length ≤ N

theorem value_eq_zero_outside (P : ProgressionSum) (n : ℤ)
    (h : ∀ p ∈ P, n ∉ p.progression.points) : value P n = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have hp := h p (by simp)
    have hP := ih (fun q hq => h q (by simp [hq]))
    simpa [value, Term.value, indicator, hp] using hP

theorem mem_exceptions_iff {n : ℤ} {A : Finset ℤ} {P : ProgressionSum} :
    n ∈ exceptions A P ↔ indicator A n ≠ value P n := by
  classical
  simp only [exceptions, Finset.mem_filter, and_iff_right_iff_imp]
  contrapose!
  intro h
  have ha : n ∉ A := fun hn => h (by simp [domain, hn])
  have hp : ∀ p ∈ P, n ∉ p.progression.points := by
    intro p hp hn
    apply h
    simp only [domain, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨p, hp, hn⟩
  simp [indicator, ha, value_eq_zero_outside P n hp]

theorem exception_count_le_energy (A : Finset ℤ) (P : ProgressionSum) :
    ((exceptions A P).card : ℤ) ≤ errorEnergy A P := by
  classical
  calc
    _ = ∑ n ∈ domain A P, (if indicator A n ≠ value P n then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp [exceptions]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n _
      split_ifs with h
      · have hn : indicator A n - value P n ≠ 0 := sub_ne_zero.mpr h
        have hpos := sq_pos_of_ne_zero hn
        omega
      · positivity

def interval (N : ℕ) : Finset ℤ := (AP.mk 0 1 (by decide) N).points

def IsProgression (A : Finset ℤ) : Prop := ∃ p : AP, A = p.points

/-- The large-cardinality conclusion of Theorem 4.1, including the uniform gap. -/
def ExactGap : Prop :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ A.card →
    ¬ IsProgression A → fourierL1 (interval A.card) + ξ ≤ fourierL1 A

end Littlewood
