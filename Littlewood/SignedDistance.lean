module

public import Littlewood.SignedProgressionDistance
public import Littlewood.WindowOscillation

@[expose] public section

/-! Squared distance of a finite integer progression sum to a signed or
alternating progression, including the zero function (an empty progression). -/
noncomputable section
open Finset
open scoped Classical
namespace Littlewood

def modulatedError (P : ProgressionSum) (p : AP) (ε u : ℤ) : ℤ :=
  ∑ x ∈ activeSupport P ∪ p.points,(value P x-p.modulated ε u x)^2

theorem modulatedError_nonneg (P : ProgressionSum) (p : AP) (ε u : ℤ) : 0 ≤ modulatedError P p ε u :=
  sum_nonneg (fun _ _ => sq_nonneg _)

private theorem signedDistance_exists (P : ProgressionSum) :
    ∃ d : ℕ, ∃ (p : AP) (ε u : ℤ),|ε|=1 ∧ |u|=1 ∧ (d:ℤ)=modulatedError P p ε u := by
  let p : AP := ⟨0,1,by decide,0⟩
  exact ⟨(modulatedError P p 1 1).toNat,p,1,1,by decide,by decide,Int.toNat_of_nonneg (modulatedError_nonneg ..)⟩

def signedDistance (P : ProgressionSum) : ℕ := Nat.find (signedDistance_exists P)

theorem signedDistance_attained (P : ProgressionSum) :
    ∃ (p : AP) (ε u : ℤ),|ε|=1 ∧ |u|=1 ∧ (signedDistance P:ℤ)=modulatedError P p ε u :=
  Nat.find_spec (signedDistance_exists P)

theorem signedDistance_le (P : ProgressionSum) (p : AP) (ε u : ℤ) (he : |ε|=1) (hu : |u|=1) :
    (signedDistance P:ℤ) ≤ modulatedError P p ε u := by
  have eq := Int.toNat_of_nonneg (modulatedError_nonneg P p ε u)
  rw [← eq]; exact_mod_cast Nat.find_min' (signedDistance_exists P) ⟨p,ε,u,he,hu,eq⟩

theorem signedDistance_support (P : ProgressionSum) :
    signedDistance P ≤ P.length^2*(activeSupport P).card := by
  let p : AP := ⟨0,1,by decide,0⟩
  have emp : p.points=∅ := by simp [p,AP.points]
  have h := signedDistance_le P p 1 1 (by decide) (by decide)
  simp only [modulatedError,AP.modulated,emp,not_mem_empty,if_false,sub_zero,union_empty] at h
  have row (x : ℤ) : (value P x)^2 ≤ (P.length:ℤ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_progression_value ..) _
  have hh := h.trans (sum_le_sum (fun x _ => row x))
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh; exact_mod_cast hh

theorem signedDistance_of_values (P Q : ProgressionSum) (h : ∀ x,value P x=value Q x) :
    signedDistance P=signedDistance Q := by
  have supp : activeSupport P=activeSupport Q := by ext x; simp only [mem_activeSupport,h]
  have eq (p : AP) (ε u : ℤ) : modulatedError P p ε u=modulatedError Q p ε u := by
    simp only [modulatedError,supp,h]
  apply le_antisymm
  · obtain ⟨p,e,u,he,hu,hd⟩ := signedDistance_attained Q
    exact_mod_cast (signedDistance_le P p e u he hu).trans_eq ((eq ..).trans hd.symm)
  · obtain ⟨p,e,u,he,hu,hd⟩ := signedDistance_attained P
    exact_mod_cast (signedDistance_le Q p e u he hu).trans_eq ((eq ..).symm.trans hd.symm)

end Littlewood
