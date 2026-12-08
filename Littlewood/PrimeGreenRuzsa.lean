module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The coset-progression form of the small-doubling theorem used in Proposition 2.10. -/
noncomputable section
open scoped Pointwise
namespace Littlewood

def positiveOffsets {q : ℕ} : List (ZMod q × ℕ) → Finset (ZMod q)
  | [] => {0}
  | (j,L)::s => ((Finset.Icc (0:ℤ) (L:ℤ)).image (fun i => i • j)) + positiveOffsets s

def boxSize {q : ℕ} (s : List (ZMod q × ℕ)) : ℕ := (s.map (fun p => p.2+1)).prod

/-- The ordinary small-doubling assertion from Green–Ruzsa, Theorem 1.1,
restricted to prime cyclic ambient groups. A side with parameter L has L+1 points. -/
def PrimeGreenRuzsa : Prop :=
  ∀ K : ℝ, 0 < K → ∃ J : ℕ, ∀ (q : ℕ) (_ : q.Prime) (X : Finset (ZMod q)),
    X.Nonempty → ((X+X).card:ℝ) ≤ K*X.card →
    ∃ (H : AddSubgroup (ZMod q)) (u : ZMod q) (s : List (ZMod q × ℕ)), s.length ≤ J ∧
      (Nat.card H:ℝ)*boxSize s ≤ J*X.card ∧
      ∀ x ∈ X, ∃ h ∈ H, ∃ y ∈ positiveOffsets s, x = h+u+y

end Littlewood
