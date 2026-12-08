module

public import Littlewood.RandomPeriodReduction

@[expose] public section

/-! Lemma 2.21 for any number of independent random shifts, reduced to
the deterministic inverse assertion of Lemma 2.20. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

def coeffDiffs : List ℤ → Coefficients → Coefficients
  | [], a => a
  | s::H, a => coeffDiff s (coeffDiffs H a)

theorem coeffDiffs_comm (H : List ℤ) (s : ℤ) (a : Coefficients) :
    coeffDiffs H (coeffDiff s a) = coeffDiff s (coeffDiffs H a) := by
  induction H with
  | nil => rfl
  | cons h H ih => simp only [coeffDiffs,ih,coeffDiff_comm h s]

/-- Allowed deterministic displacements, with one multiplier per direction. -/
def directionWindows (T : ℝ) : List ℕ → Set (List ℤ)
  | [] => {[]}
  | q::Q => {H | ∃ (z : ℤ) (J : List ℤ), 0 ≤ z ∧ (z:ℝ) ≤ T ∧ J ∈ directionWindows T Q ∧ H = (z*q)::J}

theorem directionWindows_mono {T T' : ℝ} (h : T ≤ T') (Q : List ℕ) :
    directionWindows T Q ⊆ directionWindows T' Q := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    rintro H ⟨z,J,hz,ht,hJ,rfl⟩; exact ⟨z,J,hz,ht.trans h,ih hJ,rfl⟩

/-- Bounding every finite partial sum is equivalent to bounding the full
squared error, since the coefficient function and the sum have finite support. -/
def coeffApprox (a : Coefficients) (P : ProgressionSum) (D : ℝ) : Prop :=
  ∀ X : Finset ℤ, (∑ x ∈ X, ((a x:ℝ)-(value P x:ℝ))^2) ≤ D

def approxBy (a : Coefficients) (t : ℝ) (C : ℕ) : Prop :=
  ∃ P : ProgressionSum, P.length ≤ C ∧ coeffApprox a P (C*t)

theorem approxBy_mono {a : Coefficients} {C C' : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : C ≤ C') : approxBy a t C → approxBy a t C' := by
  rintro ⟨P,hP,hE⟩; exact ⟨P,hP.trans h,fun X => (hE X).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht)⟩

/-- Lemma 2.20, omitting its extra assertion about the differences of the
approximating progressions. This is sufficient for the random-shift theorem. -/
def DeterministicWindowInverse : Prop :=
  ∀ (m : ℕ) (c Λ : ℝ), 0 < c → 0 < Λ → ∃ (C : ℕ) (t₀ : ℝ),
  ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ Q : List ℕ, Q.length = m → (∀ q ∈ Q, 0 < q) →
  ∀ a : Coefficients, (∀ H ∈ directionWindows (c*t) Q, coeffEnergy (coeffDiffs H a) ≤ Λ*t) → approxBy a t C

def MixedWindowInverse (k : ℕ) : Prop :=
  ∀ (m : ℕ) (c L Λ r : ℝ), 0 < c → 0 < L → 0 < Λ → 0 < r → ∃ (C : ℕ) (t₀ : ℝ),
  ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ Q : List ℕ, Q.length = m → (∀ q ∈ Q, 0 < q) →
  ∀ (a : Coefficients) (p : Fin k → PMF ℤ), (∀ i x, (p i).toMeasure.real {x} ≤ L/t) →
  r ≤ (shiftProductLaw p).real
    {w | ∀ H ∈ directionWindows (c*t) Q, coeffEnergy (coeffDiffs (List.ofFn w) (coeffDiffs H a)) ≤ Λ*t} → approxBy a t C

theorem mixed_window_inverse (hdet : DeterministicWindowInverse) (k : ℕ) : MixedWindowInverse k := by
  induction k with
  | zero =>
    intro m c L Λ r hc _ hΛ hr
    obtain ⟨C,t₀,main⟩ := hdet m c Λ hc hΛ
    refine ⟨C,t₀,?_⟩
    intro t h₀ ht Q hlen hq a p _ hprob
    apply main t h₀ ht Q hlen hq a
    by_contra! h
    obtain ⟨H,hH,hbad⟩ := h
    have he : {w : Fin 0 → ℤ | ∀ J ∈ directionWindows (c*t) Q, coeffEnergy (coeffDiffs (List.ofFn w) (coeffDiffs J a)) ≤ Λ*t} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr; intro w hw; exact (not_le_of_gt hbad) (by simpa [coeffDiffs] using hw H hH)
    rw [he,measureReal_empty] at hprob; linarith
  | succ k ih =>
    intro m c L Λ r hc hL hΛ hr
    obtain ⟨Λ',r',u,hΛ',hr',elim⟩ := remove_random_period hL hΛ hr
    obtain ⟨C₀,u₀,base⟩ := ih m c L Λ' r' hc hL hΛ' hr'
    let d := min c 1
    obtain ⟨C₁,u₁,nextDir⟩ := ih (m+1) d L Λ' r' (lt_min hc zero_lt_one) hL hΛ' hr'
    refine ⟨max C₀ C₁,max u (max u₀ u₁),?_⟩
    intro t h₀ ht Q hlen hq a p hatom hprob
    let I := {H : List ℤ // H ∈ directionWindows (c*t) Q}
    let v (w : Fin k → ℤ) (H : I) := coeffDiffs (List.ofFn w) (coeffDiffs H.val a)
    have h := elim t ((le_max_left ..).trans h₀) ht k I v p (hatom 0)
    have he : r ≤ (shiftProductLaw p).real {w | ∀ i, coeffEnergy (coeffDiff (w 0) (v (fun j => w j.succ) i)) ≤ Λ*t} := by
      apply hprob.trans; refine measureReal_mono ?_; intro w hw H
      simpa only [List.ofFn_succ,coeffDiffs,v] using hw H.val H.property
    have hu := (le_max_right u (max u₀ u₁)).trans h₀
    have ha (i : Fin k) (x : ℤ) := hatom i.succ x
    rcases h he with hs | ⟨q,hq',hg⟩
    · apply approxBy_mono ht.le (le_max_left ..)
      apply base t ((le_max_left ..).trans hu) ht Q hlen hq a (fun i => p i.succ) ha
      exact hs.trans (measureReal_mono (fun w hw H hH => hw ⟨H,hH⟩))
    · apply approxBy_mono ht.le (le_max_right ..)
      apply nextDir t ((le_max_right ..).trans hu) ht (q::Q) (by simp [hlen]) (by simpa using And.intro hq' hq) a (fun i => p i.succ) ha
      apply hg.trans; refine measureReal_mono ?_
      rintro w hw H ⟨z,J,hz,hzt,hJ,rfl⟩
      have hJ' := directionWindows_mono (mul_le_mul_of_nonneg_right (min_le_left c 1) ht.le) Q hJ
      have hzt' : |(z:ℝ)| ≤ t := by
        rw [abs_of_nonneg (by exact_mod_cast hz)]
        exact hzt.trans (by simpa using mul_le_mul_of_nonneg_right (min_le_right c 1) ht.le)
      exact (coeffDiffs_comm ..) ▸ hw ⟨J,hJ'⟩ z hzt'

/-- The full random-shift statement, for arbitrary integer coefficients,
with a single remaining deterministic hypothesis. -/
theorem random_small_differences_of_deterministic (hdet : DeterministicWindowInverse)
    (k : ℕ) {L Λ r : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hr : 0 < r) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (a : Coefficients) (p : Fin k → PMF ℤ),
    (∀ i x, (p i).toMeasure.real {x} ≤ L/t) →
    r ≤ (shiftProductLaw p).real {w | coeffEnergy (coeffDiffs (List.ofFn w) a) ≤ Λ*t} → approxBy a t C := by
  obtain ⟨C,u,main⟩ := mixed_window_inverse hdet k 0 1 L Λ r zero_lt_one hL hΛ hr
  refine ⟨C,u,?_⟩; intro t hu ht a p ha hp
  apply main t hu ht [] rfl (by simp) a p ha
  simpa [directionWindows,coeffDiffs] using hp

def indicatorCoeffs (A : Finset ℤ) : Coefficients :=
  Finsupp.onFinset A (indicator A) (fun x h => by by_contra! hn; exact h (by simp [indicator,hn]))

theorem indicator_diff_energy (A : Finset ℤ) (H : List ℤ) :
    coeffEnergy (coeffDiffs H (indicatorCoeffs A)) = diffEnergy A H := by
  have he (H : List ℤ) (x : ℤ) : coeffDiffs H (indicatorCoeffs A) x = differences H (indicator A) x := by
    induction H generalizing x with
    | nil => rfl
    | cons s H ih => simp only [coeffDiffs,coeffDiff_apply,differences,difference,ih]
  let a := coeffDiffs H (indicatorCoeffs A)
  have hsub : a.support ⊆ diffFrequencies A H := by
    intro x hx; apply Classical.byContradiction; intro hn
    exact Finsupp.mem_support_iff.mp hx ((he H x).trans (diff_zero_outside _ _ hn))
  have h := sum_subset (f := fun x => (a x:ℝ)^2) hsub
    (fun x _ hx => by simp [Finsupp.not_mem_support_iff.mp hx])
  simpa only [a,coeffEnergy,he,diffEnergy] using h

theorem smallDifferencesInverse_of_deterministic (hdet : DeterministicWindowInverse) (k : ℕ) :
    SmallDifferencesInverse k := by
  intro L hL
  obtain ⟨C,u,main⟩ := random_small_differences_of_deterministic hdet k (Λ := 1) (r := 1/4) hL zero_lt_one (by norm_num)
  refine ⟨C,u,?_⟩; intro t hu ht A p ha hp
  obtain ⟨P,hP,hE⟩ := main t hu ht (indicatorCoeffs A) p ha (by simpa only [indicator_diff_energy,one_mul] using hp)
  refine ⟨P,hP,?_⟩
  simpa [errorEnergy,indicatorCoeffs] using hE (domain A P)

end Littlewood
