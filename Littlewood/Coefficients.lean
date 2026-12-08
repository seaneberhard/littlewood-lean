module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-! The integer coefficient obstruction in the equality case of (4.3).
A nonzero integer matrix with zero row and column sums has energy at least four. -/
namespace Littlewood
open Finset

private theorem second_nonzero {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    (hs : ∑ i ∈ S, f i = 0) {i} (hi : i ∈ S) (hfi : f i ≠ 0) :
    ∃ j ∈ S, j ≠ i ∧ f j ≠ 0 := by
  by_contra! h
  have hsum := Finset.sum_eq_single_of_mem i hi h
  exact hfi (hsum.symm.trans hs)

private theorem pair_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {i j} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    f i + f j ≤ ∑ k ∈ S, f k := by
  have hsub : ({i,j} : Finset ι) ⊆ S := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · simpa [Finset.mem_singleton.mp hk] using hj
  simpa [hij] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hf k hk)

private theorem two_le_row_energy {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    (hs : ∑ i ∈ S, f i = 0) {i} (hi : i ∈ S) (hfi : f i ≠ 0) :
    2 ≤ ∑ j ∈ S, (f j)^2 := by
  obtain ⟨j,hj,hji,hfj⟩ := second_nonzero S f hs hi hfi
  have hh := pair_le_sum S (fun n => (f n)^2) (fun _ _ => sq_nonneg _) hi hj hji.symm
  have h₁ := sq_pos_of_ne_zero hfi
  have h₂ := sq_pos_of_ne_zero hfj
  omega

theorem four_le_coefficient_energy {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (S : Finset κ) (a : ι → κ → ℤ)
    (hrow : ∀ i ∈ R, ∑ j ∈ S, a i j = 0)
    (hcol : ∀ j ∈ S, ∑ i ∈ R, a i j = 0)
    {i j} (hi : i ∈ R) (hj : j ∈ S) (hij : a i j ≠ 0) :
    4 ≤ ∑ u ∈ R, ∑ v ∈ S, (a u v)^2 := by
  obtain ⟨k,hk,hki,hkj⟩ := second_nonzero R (fun u => a u j) (hcol j hj) hi hij
  have h₁ := two_le_row_energy S (a i) (hrow i hi) hj hij
  have h₂ := two_le_row_energy S (a k) (hrow k hk) hj hkj
  have hh := pair_le_sum R (fun u => ∑ v ∈ S, (a u v)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi hk hki.symm
  omega

/-- Applied to the coefficients of (1-z)P after Parseval gives energy ≤ 2. -/
theorem coefficient_rigidity {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (S : Finset κ) (a : ι → κ → ℤ)
    (hrow : ∀ i ∈ R, ∑ j ∈ S, a i j = 0)
    (hcol : ∀ j ∈ S, ∑ i ∈ R, a i j = 0)
    (henergy : ∑ u ∈ R, ∑ v ∈ S, (a u v)^2 ≤ 2) :
    ∀ i ∈ R, ∀ j ∈ S, a i j = 0 := by
  intro i hi j hj
  by_contra hn
  have := four_le_coefficient_energy R S a hrow hcol hi hj hn
  omega

end Littlewood
