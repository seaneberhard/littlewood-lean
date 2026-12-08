module

public import Littlewood.ShiftSelection
public import Littlewood.Reconstruction

@[expose] public section

/-! The precise specialization of Lemma 2.21 needed by 3.12, and its
application to the actual counterexample sequence of Lemma 3.2. -/
noncomputable section
open MeasureTheory Filter
open scoped Pointwise
namespace Littlewood

/-- Only indicators, probability threshold 1/4 and energy threshold t are
needed. MixedDifferences derives this input from the deterministic inverse theorem. -/
def SmallDifferencesInverse (k : ℕ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t →
    ∀ (A : Finset ℤ) (p : Fin k → PMF ℤ),
      (∀ i x, (p i).toMeasure.real {x} ≤ L/t) →
      1/4 ≤ (shiftProductLaw p).real {h | diffEnergy A (List.ofFn h) ≤ t} →
      ∃ P : ProgressionSum, P.length ≤ C ∧ (errorEnergy A P:ℝ) ≤ C*t

theorem eventually_retains_energy {k : ℕ} (hInv : SmallDifferencesInverse k)
    (A : ℕ → Finset ℤ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ P : ProgressionSum, P.length ≤ C →
      (C:ℝ)*t n < errorEnergy (A n) P)
    (p : ℕ → Fin k → PMF ℤ) {L : ℝ} (hL : 0 < L)
    (hatom : ∀ᶠ n in atTop, ∀ i x, (p n i).toMeasure.real {x} ≤ L/t n) :
    ∀ᶠ n in atTop, (shiftProductLaw (p n)).real {h | diffEnergy (A n) (List.ofFn h) ≤ t n} < 1/4 := by
  obtain ⟨C,t₀,hC⟩ := hInv L hL
  filter_upwards [ht.eventually_ge_atTop t₀,ht.eventually_gt_atTop 0,hbad C,hatom] with n hn hn₀ hb ha
  by_contra! h
  obtain ⟨P,hp,he⟩ := hC _ hn hn₀ _ (p n) ha h
  exact (not_le_of_gt (hb P hp)) he

/-- The geometric atom bound and the nontrivial probability of retaining
energy hold for one family of laws. A common dilation works for all n,i. -/
theorem shifts_for_counterexamples {k J : ℕ} (hInv : SmallDifferencesInverse k)
    (A : ℕ → Finset ℤ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (hpos : ∀ n, 0 < t n)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ P : ProgressionSum, P.length ≤ C →
      (C:ℝ)*t n < errorEnergy (A n) P)
    (Q : ℕ → Fin k → ThickProgression) (hc : ∀ n i, (Q n i).controlled J (t n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (m : ℕ → Fin k → ℕ) (p : ℕ → Fin k → PMF ℤ),
      (∀ n i, 0 < m n i ∧ 2*m n i ≤ j) ∧
      (∀ n i h, (p n i h).toReal = waveWeight (m n i • (Q n i).carrier) h) ∧
      (∀ n i y, y ∈ (Q n i).carrier → 1-ε ≤ (shiftTransform (p n i) y).re) ∧
      (∀ᶠ n in atTop, (shiftProductLaw (p n)).real {h | diffEnergy (A n) (List.ofFn h) ≤ t n} < 1/4) := by
  obtain ⟨j,hj,H⟩ := progression_shift_law J hε
  choose m p hm hmj hmass ha heven hon hoff hdiff using fun n i => H (Q n i) (hc n i).1
  refine ⟨j,m,p,fun n i => ⟨hm n i,hmj n i⟩,hmass,hon,?_⟩
  let L := (j:ℝ)^(J+1)*(J+1:ℝ)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  apply eventually_retains_energy hInv A t ht hbad p (L := L) (by dsimp [L]; positivity)
  apply Filter.Eventually.of_forall
  intro n i x; apply (ha n i x).trans
  apply (le_div_iff₀ (hpos n)).mpr
  rw [mul_assoc,mul_comm (torusHaar.real _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(hc n i).2]

end Littlewood
