module

public import Littlewood.BohrOverlap
public import Littlewood.OverlapIntegral

@[expose] public section

/-! Lemma 2.26. At common zeros of the denominators the truncated
reciprocal kernel takes its cap value. -/
noncomputable section
open MeasureTheory Finset Set Real
namespace Littlewood

def cappedTwoFrequency (k q : ℕ) (m : ℝ) (x : Torus) : ℝ :=
  let u := max ‖k • x‖ ‖q • x‖
  if u = 0 then m else min m (1/(2*u))

theorem cappedKernel_measurable (k q : ℕ) (m : ℝ) : Measurable (cappedTwoFrequency k q m) := by
  have hu := (continuous_id.nsmul k).norm.max ((continuous_id.nsmul q).norm : Continuous (fun x : Torus => ‖q • x‖))
  exact Measurable.ite (measurableSet_eq_fun hu.measurable measurable_const) measurable_const
    (measurable_const.min (measurable_const.div (measurable_const.mul hu.measurable)))

theorem cappedKernel_bounds (k q : ℕ) {m : ℝ} (hm : 0 ≤ m) (x : Torus) :
    0 ≤ cappedTwoFrequency k q m x ∧ cappedTwoFrequency k q m x ≤ m := by
  dsimp [cappedTwoFrequency]; split
  · exact ⟨hm,le_rfl⟩
  · exact ⟨le_min hm (by positivity),min_le_left ..⟩

theorem cappedKernel_integrable (k q : ℕ) {m : ℝ} (hm : 0 ≤ m) : Integrable (cappedTwoFrequency k q m) torusHaar := by
  apply (MemLp.of_bound (p := 1) (cappedKernel_measurable k q m).aestronglyMeasurable m
    (ae_of_all _ fun x => ?_)).integrable le_rfl
  exact (Real.norm_of_nonneg (cappedKernel_bounds k q hm x).1).le.trans (cappedKernel_bounds k q hm x).2

/-- All measurable windows and all positive frequencies, including equal
frequencies. The quadratic tail integral contributes at most 1/t. -/
theorem two_frequency_integral (V : Set Torus) {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) :
    (∫ x in V, cappedTwoFrequency k q m x ∂torusHaar) ≤ t*torusHaar.real V+1/t+
      ((k.gcd q:ℝ)/(max k q:ℕ))*max 0 (log (m/t)) := by
  let u (x : Torus) := max ‖k • x‖ ‖q • x‖
  have hu₀ (x : Torus) : 0 ≤ u x := (norm_nonneg _).trans (le_max_left ..)
  apply overlap_integral_of_levels _ (cappedKernel_measurable ..) (fun x => (cappedKernel_bounds k q hm x).1)
    V ht (by positivity) (fun x => (cappedKernel_bounds k q hm x).2)
  intro a ha
  have hap : 0 < a := ht.trans_le ha
  let r := 1/(2*a)
  have hr : 0 < r := by dsimp [r]; positivity
  have subset : {x | a < cappedTwoFrequency k q m x} ⊆ bohrBand k r ∩ bohrBand q r := by
    intro x hx
    change a < (if u x = 0 then m else min m (1/(2*u x))) at hx
    have h : u x < r := by
      by_cases hz : u x = 0
      · simpa [hz] using hr
      · rw [if_neg hz] at hx
        have hux := (lt_div_iff₀ (mul_pos (by norm_num) (lt_of_le_of_ne (hu₀ x) (Ne.symm hz)))).mp (hx.trans_le (min_le_right ..))
        apply (lt_div_iff₀ (by positivity : 0 < 2*a)).mpr; linarith only [hux]
    exact ⟨(le_max_left ..).trans_lt h,(le_max_right ..).trans_lt h⟩
  apply (measureReal_mono subset).trans
  have hb : torusHaar.real (bohrBand k r ∩ bohrBand q r) ≤ (2*r+(k.gcd q:ℝ)/(max k q:ℕ))*(2*r) := by
    rcases le_total k q with h|h
    · rw [max_eq_right h]; exact bohr_band_overlap hk hq hr.le
    · rw [max_eq_left h,Set.inter_comm,Nat.gcd_comm]; exact bohr_band_overlap hq hk hr.le
  apply hb.trans_eq
  dsimp only [r]; ring

end Littlewood
