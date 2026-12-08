module

public import Littlewood.SingleDirection

@[expose] public section

/-! Full one-shift case of Lemma 2.21. Both the probability and energy
thresholds are arbitrary, as are the finitely supported integer coefficients. -/
noncomputable section
open MeasureTheory
namespace Littlewood

theorem random_single_period {L Λ r : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hr : 0 < r) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (a : Coefficients) (μ : Measure ℤ) [IsProbabilityMeasure μ],
    (∀ x, μ.real {x} ≤ L/t) → r ≤ μ.real {s | coeffEnergy (coeffDiff s a) ≤ Λ*t} → approxBy a t C := by
  let c := r/L
  have hc : 0 < c := div_pos hr hL
  obtain ⟨M,_,k,_,_,main⟩ := approximate_periods hc hΛ
  let B := (2*k:ℝ)^2*Λ+1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨K,u,one⟩ := deterministic_single_direction (c := 1) zero_lt_one hB
  let A := 2*(⌈4*M/c⌉₊:ℝ)^2*Λ
  let C := max ⌈A⌉₊ K
  have hA : A ≤ C := (Nat.le_ceil A).trans (by exact_mod_cast le_max_left ⌈A⌉₊ K)
  refine ⟨C,max u (max 1 (2/c)),?_⟩
  intro t h₀ ht a μ _ hatom hmass
  let S := {s : ℤ | coeffEnergy (coeffDiff s a) ≤ Λ*t}
  have hd := dense_section μ S hL ht hatom hmass
  have hu := (le_max_right u (max 1 (2/c))).trans h₀
  have hc' := (div_le_iff₀ hc).mp ((le_max_right 1 (2/c)).trans hu)
  obtain ⟨large,small⟩ := main t ((le_max_left ..).trans hu) (by linarith) a a.support S
    (fun _ => Finsupp.mem_support_iff) hd (fun s hs => (coeffDiff_energy s a).ge.trans hs)
  by_cases h : (a.support.card:ℝ) ≤ M*t
  · refine ⟨[],Nat.zero_le _,?_⟩
    intro X; simpa [value] using (coeffEnergy_partial a X).trans ((small M h).trans (mul_le_mul_of_nonneg_right hA ht.le))
  obtain ⟨P,_,_,hz⟩ := large (lt_of_not_ge h)
  have hp (z : ℤ) (hz₀ : 0 ≤ z) (hzt : (z:ℝ) ≤ 1*t) : coeffEnergy (coeffDiff (z*P.step) a) ≤ B*t := by
    have hh := hz z (by rwa [abs_of_nonneg (by exact_mod_cast hz₀),← one_mul t])
    have he := signed_shift_energy_bound (a := a) (mul_nonneg hΛ.le ht.le) (fun s (hs : s ∈ S) => hs) k _ hh
    dsimp [B]; linarith only [he,ht]
  obtain ⟨T,hT,_,hE⟩ := one t ((le_max_left ..).trans h₀) ht a P.step P.step_pos hp
  exact approxBy_mono ht.le (le_max_right ..) ⟨T,hT,hE⟩

end Littlewood
