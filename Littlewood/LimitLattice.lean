module

public import Littlewood.Relations
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-! Integral coordinates for the limiting torus of a sequence of
integer frequency vectors in the proof of Theorem 4.1. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Littlewood

/-- The dual of the limiting torus is a torsion-free finitely generated
quotient. The rows of the matrix represent the original coordinates. -/
theorem relation_matrix {d : Type*} [Fintype d] (Λ : AddSubgroup (d → ℤ))
    (sat : ∀ (c : d → ℤ) (k : ℤ), k ≠ 0 → k • c ∈ Λ → c ∈ Λ) :
    ∃ r : ℕ,∃ M : d → Fin r → ℤ,∀ c : d → ℤ,(∀ j,∑ i,c i*M i j=0) ↔ c ∈ Λ := by
  classical
  let S := Λ.toIntSubmodule
  let G := (d → ℤ) ⧸ S
  letI : NoZeroSMulDivisors ℤ G := ⟨by
    intro k x hk
    by_cases z : k=0
    · exact Or.inl z
    right
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      apply sat a k z
      exact (Submodule.Quotient.mk_eq_zero S).mp hk⟩
  let b := Module.finBasis ℤ G
  let f := b.equivFun.toLinearMap.comp S.mkQ
  let M (i : d) := f (Pi.single i 1)
  refine ⟨_,M,?_⟩; intro c
  have split : c=∑ i,c i • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  have calcF (j) : f c j=∑ i,c i*M i j := by
    conv_lhs => rw [split,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,M]
  have inj : f c=0 ↔ c ∈ Λ := by
    change b.equivFun (S.mkQ c)=0 ↔ c ∈ Λ
    rw [map_eq_zero_iff _ b.equivFun.injective]
    exact Submodule.Quotient.mk_eq_zero S
  rw [← inj,funext_iff]; exact forall_congr' fun j => by rw [calcF]; rfl

def frequencyRelation {d : Type*} [Fintype d] (v : d → ℤ) : (d → ℤ) →+ ℤ where
  toFun c := ∑ i,c i*v i
  map_zero' := by simp
  map_add' := by intro a b; simp [add_mul,sum_add_distrib]

theorem stabilized_frequency_matrix {d : Type*} [Fintype d] (v : ℕ → d → ℤ) :
    ∃ (φ : ℕ → ℕ) (r : ℕ) (M : d → Fin r → ℤ),StrictMono φ ∧ ∀ c : d → ℤ,
      ∀ᶠ n in atTop,(∑ i,c i*v (φ n) i=0 ↔ ∀ j,∑ i,c i*M i j=0) := by
  obtain ⟨φ,Λ,hφ,ev,sat⟩ := stabilize_relations (fun n => frequencyRelation (v n))
  obtain ⟨r,M,hM⟩ := relation_matrix Λ sat
  exact ⟨φ,r,M,hφ,fun c => (ev c).mono (fun _ h => h.trans (hM c).symm)⟩

end Littlewood
