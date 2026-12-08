module

public import Littlewood.DeterministicStep
public import Littlewood.WindowReordering

@[expose] public section

/-! Lemmas 2.20 and 2.21, including the exact family of allowed lcm steps
in the deterministic result. -/
noncomputable section
open Finset MeasureTheory
namespace Littlewood

theorem deterministic_integer_inverse (m : ℕ) {c Λ : ℝ} (hc : 0 < c) (_hΛ : 0 < Λ) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t →
    ∀ Q : List ℕ, Q.length = m → (∀ q ∈ Q, 0 < q) → ∀ a : Coefficients,
    (∀ H ∈ directionWindows (c*t) Q, coeffEnergy (coeffDiffs H a) ≤ Λ*t) →
    ∃ P : ProgressionSum, P.length ≤ C ∧ (∀ u ∈ P, u.progression.step ∈ lcmFamily Q.toFinset) ∧ coeffApprox a P (C*t) := by
  classical
  induction m with
  | zero =>
    refine ⟨⌈Λ⌉₊,0,?_⟩; intro t _ ht Q hQ _ a hh
    have hnil := List.length_eq_zero_iff.mp hQ
    subst Q
    refine ⟨[],Nat.zero_le _,by simp,?_⟩
    have he := hh [] (by simp [directionWindows])
    intro X
    simpa [value,coeffDiffs] using (coeffEnergy_partial a X).trans (he.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) ht.le))
  | succ m ih =>
    obtain ⟨M,u,smaller⟩ := ih
    obtain ⟨C,t₀,step⟩ := deterministic_direction_step (Λ := (M:ℝ)+1) hc (by positivity) (2^m) M
    refine ⟨C,max t₀ u,?_⟩; intro t ht₀ ht Q hlen hpos a hdiff
    have hn : Q.toFinset.Nonempty := by
      cases Q with
      | nil => simp at hlen
      | cons d D => exact ⟨d,by simp⟩
    let q := Q.toFinset.min' hn
    have hqL : q ∈ Q := List.mem_toFinset.mp (Q.toFinset.min'_mem hn)
    have hq := hpos q hqL
    let R := Q.erase q
    have perm : (q::R).Perm Q := (List.perm_cons_erase hqL).symm
    have hR : R.length = m := by have he := perm.length_eq; simp only [List.length_cons,hlen] at he; omega
    have hsub (s : ℕ) (hs : s ∈ R) : s ∈ Q := perm.mem_iff.mp (List.mem_cons_of_mem _ hs)
    let I := lcmFamily R.toFinset
    have hI : I.card ≤ 2^m := (card_lcmFamily _).trans (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le R |>.trans hR.le))
    have hmin : ∀ d ∈ I, q ≤ d := fun d hd => lcmFamily_lower hq (fun j (hj : j ∈ R.toFinset) =>
      Q.toFinset.min'_le j (List.mem_toFinset.mpr (hsub j (List.mem_toFinset.mp hj)))) hd
    have hyp (h : ℕ) (hh : h ≤ ⌊c*t⌋₊) : ∃ P : ProgressionSum, P.length ≤ M ∧
        (∀ v ∈ P, v.progression.step ∈ I) ∧ coeffApprox (coeffDiff ((h:ℤ)*q) a) P (M*t) := by
      apply smaller t ((le_max_right ..).trans ht₀) ht R hR (fun s hs => hpos s (hsub s hs))
      intro G hG
      have eh : (h:ℝ) ≤ c*t := (Nat.le_floor_iff (mul_nonneg hc.le ht.le)).mp hh
      have H : (((h:ℤ)*q)::G) ∈ directionWindows (c*t) (q::R) :=
        ⟨h,G,Int.natCast_nonneg _,by exact_mod_cast eh,hG,rfl⟩
      obtain ⟨J,hJ,hperm⟩ := permute_window perm (c*t) _ H
      have he := coeffDiffs_perm hperm a
      rw [coeffDiffs_comm]; exact (congrArg coeffEnergy he).le.trans (hdiff J hJ)
    let P (h : ℕ) := if hh : h ≤ ⌊c*t⌋₊ then (hyp h hh).choose else []
    have happ (h : ℕ) (hh : h ≤ ⌊c*t⌋₊) : (P h).length ≤ M ∧ (∀ v ∈ P h, v.progression.step ∈ I) ∧
        coeffApprox (coeffDiff ((h:ℤ)*q) a) (P h) (((M:ℝ)+1)*t) := by
      rw [show P h = (hyp h hh).choose by simp [P,hh]]
      obtain ⟨h₁,h₂,h₃⟩ := (hyp h hh).choose_spec
      exact ⟨h₁,h₂,fun X => (h₃ X).trans (by linarith only [ht])⟩
    obtain ⟨T,hT,hs,hr⟩ := step t ((le_max_left ..).trans ht₀) ht q hq I hI hmin a P happ
    refine ⟨T,hT,?_,hr⟩
    intro v hv
    obtain ⟨U,hU,hn,eq⟩ := mem_lcmFamily.mp (hs v hv)
    rw [← eq]; apply lcmFamily_closed U id Q.toFinset _ hn
    intro s hs; rcases mem_insert.mp (hU hs) with eq|h
    · rw [eq]; exact mem_own_lcmFamily (List.mem_toFinset.mpr hqL)
    · exact lcmFamily_mono (fun j hj => List.mem_toFinset.mpr (hsub j (List.mem_toFinset.mp hj))) h

theorem deterministicWindowInverse_proved : DeterministicWindowInverse := by
  intro m c Λ hc hΛ
  obtain ⟨C,u,main⟩ := deterministic_integer_inverse m hc hΛ
  refine ⟨C,u,?_⟩; intro t h₀ ht Q hlen hpos a hdiff
  obtain ⟨P,hP,_,hE⟩ := main t h₀ ht Q hlen hpos a hdiff; exact ⟨P,hP,hE⟩

theorem random_integer_inverse (k : ℕ) {L Λ r : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hr : 0 < r) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (a : Coefficients) (p : Fin k → PMF ℤ),
    (∀ i x, (p i).toMeasure.real {x} ≤ L/t) →
    r ≤ (shiftProductLaw p).real {w | coeffEnergy (coeffDiffs (List.ofFn w) a) ≤ Λ*t} → approxBy a t C :=
  random_small_differences_of_deterministic deterministicWindowInverse_proved k hL hΛ hr

theorem smallDifferencesInverse_proved (k : ℕ) : SmallDifferencesInverse k :=
  smallDifferencesInverse_of_deterministic deterministicWindowInverse_proved k

end Littlewood
