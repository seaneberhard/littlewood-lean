module

public import Littlewood.IntegerInverse

@[expose] public section

/-! Integer-energy retention for the actual shift laws in Lemma 3.12,
using the unconditional small-differences inverse theorem. -/
noncomputable section
open MeasureTheory Filter
open scoped Pointwise
namespace Littlewood

theorem counterexample_shift_laws {k J : ℕ}
    (A : ℕ → Finset ℤ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (hpos : ∀ n, 0 < t n)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ P : ProgressionSum, P.length ≤ C →
      (C:ℝ)*t n < errorEnergy (A n) P)
    (Q : ℕ → Fin k → ThickProgression) (hc : ∀ n i, (Q n i).controlled J (t n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (m : ℕ → Fin k → ℕ) (p : ℕ → Fin k → PMF ℤ),
      (∀ n i, 0 < m n i ∧ 2*m n i ≤ j) ∧
      (∀ n i h, (p n i h).toReal = waveWeight (m n i • (Q n i).carrier) h) ∧
      (∀ n i y, y ∈ (Q n i).carrier → 1-ε ≤ (shiftTransform (p n i) y).re) ∧
      (∀ᶠ n in atTop, (shiftProductLaw (p n)).real {h | diffEnergy (A n) (List.ofFn h) ≤ t n} < 1/4) :=
  shifts_for_counterexamples (smallDifferencesInverse_proved k) A t ht hpos hbad Q hc hε

end Littlewood
