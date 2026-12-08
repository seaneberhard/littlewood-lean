module

public import Littlewood.MixedDifferences
public import Littlewood.BooleanProgressions

@[expose] public section

/-! Final rounding step of the deterministic inverse argument. Off a
finite exceptional set, a strict half-integer margin forces equality. -/
noncomputable section
open Finset
namespace Littlewood

def nearestInteger (y : ℝ) : ℤ := ⌊y+1/2⌋

theorem nearestInteger_error (y : ℝ) : |(nearestInteger y:ℝ)-y| ≤ 1/2 := by
  have hlo := Int.floor_le (y+1/2)
  have hhi := Int.lt_floor_add_one (y+1/2)
  rw [abs_le]; dsimp [nearestInteger]; constructor <;> linarith

theorem nearestInteger_of_close {n : ℤ} {y : ℝ} (h : |(n:ℝ)-y| < 1/2) : nearestInteger y = n := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  apply le_antisymm
  · have h' : nearestInteger y < n+1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · exact Int.le_floor.mpr (by linarith)

theorem rounded_reconstruction {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → AP) (w : ι → ℝ)
    (a : Coefficients) (B : ProgressionSum) (E : Finset ℤ) (r : ℤ → ℝ) {D K : ℝ}
    (hr : ∑ x ∈ E, (r x)^2 ≤ D)
    (good : ∀ x ∉ E, |(a x:ℝ)-value B x-(∑ i ∈ signature I d x,w i)| < 1/2)
    (bad : ∀ x ∈ E, |(a x:ℝ)-value B x-(∑ i ∈ signature I d x,w i)| ≤ |r x|+K) :
    ∃ T : ProgressionSum, T.length ≤ 3^I.card*⌈(∑ i ∈ I, |w i|)+1/2⌉₊ ∧
      (∀ p ∈ T, IsIntersectionTerm I d p) ∧ (∀ x ∉ E, value (B++T) x = a x) ∧
      coeffApprox a (B++T) (2*D+2*(K+1/2)^2*E.card) := by
  classical
  let U (x : ℤ) := ∑ i ∈ signature I d x,w i
  let ψ (S : Finset ι) := nearestInteger (∑ i ∈ S,w i)
  let M := ⌈(∑ i ∈ I, |w i|)+1/2⌉₊
  have bound (S : Finset ι) (hS : S ⊆ I) : (ψ S).natAbs ≤ M := by
    have hE := nearestInteger_error (∑ i ∈ S,w i)
    have hu := (abs_sum_le_sum_abs w S).trans (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => abs_nonneg (w i)))
    have h₁ := abs_add_le ((ψ S:ℝ)-(∑ i ∈ S,w i)) (∑ i ∈ S,w i)
    rw [sub_add_cancel] at h₁
    change |(ψ S:ℝ)-_| ≤ _ at hE
    have h₂ : |(ψ S:ℝ)| ≤ M := (show |(ψ S:ℝ)| ≤ (∑ i ∈ I, |w i|)+1/2 by linarith).trans (Nat.le_ceil _)
    have h₃ : |ψ S| ≤ (M:ℤ) := by exact_mod_cast h₂
    exact_mod_cast (Int.natCast_natAbs (ψ S) ▸ h₃ : ((ψ S).natAbs:ℤ) ≤ (M:ℤ))
  have hzero : ψ ∅ = 0 := by apply nearestInteger_of_close; norm_num
  obtain ⟨T,hT,hterms,hval⟩ := boolean_progression_sum I d ψ M hzero bound
  have eval (x : ℤ) : value (B++T) x = value B x + nearestInteger (U x) := by
    rw [show value (B++T) x = value B x+value T x by simp [value],hval]
  have exactOff (x : ℤ) (hx : x ∉ E) : value (B++T) x = a x := by
    have he : nearestInteger (U x) = a x - value B x := nearestInteger_of_close (by simpa [U] using good x hx)
    rw [eval,he]; abel
  refine ⟨T,hT,hterms,exactOff,?_⟩
  let err (x : ℤ) := (a x:ℝ)-(value (B++T) x:ℝ)
  have row (x : ℤ) (hx : x ∈ E) : (err x)^2 ≤ 2*(r x)^2+2*(K+1/2)^2 := by
    have hΔ : err x = ((a x:ℝ)-value B x-U x) + (U x-nearestInteger (U x)) := by simp [err,eval]; ring
    have he := nearestInteger_error (U x)
    rw [abs_sub_comm] at he
    have habs := (abs_add_le ((a x:ℝ)-value B x-U x) (U x-nearestInteger (U x))).trans (add_le_add (bad x hx) he)
    rw [← hΔ] at habs
    have hsq := pow_le_pow_left₀ (abs_nonneg (err x)) habs 2
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (|r x|-(K+1/2)),sq_abs (r x)]
  intro X
  change (∑ x ∈ X, err x^2) ≤ _
  have hX := sum_subset (f := fun x => err x^2) (inter_subset_left (s₁ := X) (s₂ := E))
    (fun x hx h => by have hn : x ∉ E := fun he => h (mem_inter.mpr ⟨hx,he⟩); simp [err,exactOff x hn])
  have hE := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := X) (s₂ := E)) (f := fun x => err x^2) (fun _ _ _ => sq_nonneg _)
  have H := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at H
  linarith only [hX,hE,H,hr]

end Littlewood
