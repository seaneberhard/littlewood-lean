module

public import Littlewood.ProgressionClasses
public import Littlewood.ProgressionBudget

@[expose] public section

/-! The localized hypothesis from Lemma 2.25 and the union of the
windows in Proposition 2.27. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

/-- The part of Lemma 2.25 used for the strong asymptotic theorem, with
the nonnegative stability summand discarded. -/
def LinkedWindowLower : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : ProgressionSum) (q : ℕ) (t : ℝ), P.length ≤ k → 0 < q → 1 ≤ t →
      (∀ u ∈ P, u.progression.step ∣ q ∧ (q:ℝ) ≤ K*u.progression.step) →
      sharpConstant * max 0 (log ((activeSupport P).card/t))-C ≤
        ∫ x in frequencyWindow q t, ‖progressionSpectrum P x‖ ∂torusHaar

private theorem cap_log_bound {k n t : ℝ} (hk : 1 ≤ k) (hn : 0 ≤ n) (ht : 0 < t) :
    max 0 (log (k*n/t)) ≤ log k + max 0 (log (n/t)) := by
  have hlog := log_nonneg hk
  rcases hn.eq_or_lt with he|hp
  · simp [← he,hlog]
  rw [mul_div_assoc,log_mul (by linarith) (div_pos hp ht).ne']
  exact max_le (add_nonneg hlog (le_max_left ..)) (add_le_add_right (le_max_right ..) _)

/-- The bounded and logarithmic portions of a cross-class overlap.
The cap can use the smaller of the two supports after cancellation. -/
theorem linked_pair_loss {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Term)
    (I J : Finset ι) (V : Set Torus) {k t Λ : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hΛ : 0 < Λ)
    (hV : torusHaar.real V ≤ k/t) (hi : (I.card:ℝ) ≤ k) (hj : (J.card:ℝ) ≤ k)
    (hs : ∀ i ∈ I, ∀ j ∈ J, Λ*(Nat.gcd (T i).progression.step (T j).progression.step:ℝ)
      ≤ (max (T i).progression.step (T j).progression.step:ℕ)) :
    let F (S : Finset ι) := progressionSpectrum (subProgressions T S)
    let L (S : Finset ι) := max 0 (log ((activeSupport (subProgressions T S)).card/t))
    (∫ x in V, min ‖F I x‖ ‖F J x‖ ∂torusHaar) ≤
      k^2*(k+1+log k/Λ)+(k^2/Λ)*min (L I) (L J) := by
  intro F L
  let n (S : Finset ι) := ((activeSupport (subProgressions T S)).card:ℝ)
  have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hkp : 0 ≤ k := zero_le_one.trans hk
  have bound (S : Finset ι) (hS : (S.card:ℝ) ≤ k) (x : Torus) : ‖F S x‖ ≤ k*n S := by
    apply (spectrum_support_bound _ _).trans
    rw [subProgressions_length]; exact mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
  have side (S : Finset ι) (hc : ∀ x, min ‖F I x‖ ‖F J x‖ ≤ k*n S) :
      (∫ x in V, min ‖F I x‖ ‖F J x‖ ∂torusHaar) ≤ k^2*(k+1+log k/Λ)+(k^2/Λ)*L S := by
    have hn : 0 ≤ n S := Nat.cast_nonneg _
    have hb := cross_class_window I J (fun i => (T i).progression) (fun i => (T i).progression) V (F I) (F J)
      (subProgressions_norm T I) (subProgressions_norm T J) htp (mul_nonneg hkp hn) hΛ hc hs
    have hv : t*torusHaar.real V ≤ k := by linarith only [(le_div_iff₀ htp).mp hV,mul_comm t (torusHaar.real V)]
    have hrec : 1/t ≤ 1 := (div_le_iff₀ htp).mpr (by simpa using ht)
    have hlg := div_le_div_of_nonneg_right (cap_log_bound hk hn htp) hΛ.le
    have hx : t*torusHaar.real V+1/t+max 0 (log (k*n S/t))/Λ ≤ k+1+(log k+L S)/Λ :=
      add_le_add (add_le_add hv hrec) hlg
    have hpos : 0 ≤ t*torusHaar.real V+1/t+max 0 (log (k*n S/t))/Λ :=
      add_nonneg (add_nonneg (mul_nonneg htp.le measureReal_nonneg) (by positivity)) (div_nonneg (le_max_left ..) hΛ.le)
    apply hb.trans
    apply (mul_le_mul (show (I.card:ℝ)*J.card ≤ k^2 by rw [pow_two]; exact mul_le_mul hi hj (Nat.cast_nonneg _) hkp) hx hpos (sq_nonneg _)).trans_eq
    ring
  rcases le_total (L I) (L J) with h|h
  · rw [min_eq_left h]; exact side I fun x => (min_le_left ..).trans (bound I hi x)
  · rw [min_eq_right h]; exact side J fun x => (min_le_right ..).trans (bound J hj x)

end Littlewood
