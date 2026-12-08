module

public import Littlewood.DiagramGapEstimates
public import Littlewood.StripMahler
public import Littlewood.NonwideTermination
public import Littlewood.EqualChordLowProof
public import Littlewood.IntervalAuxiliaryScales
public import Littlewood.WideAuxiliaryScales

@[expose] public section

/-! The two single-scale bounds and the wide bisection estimate hold for every
diagram to which they apply. The remaining energy estimates concern simple rays. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams

/-- The two single-scale inequalities used in the proof of Lemma 4.15. -/
theorem auxiliaryScaleBounds_proved : AuxiliaryScaleBounds := by
  intro G
  by_cases wide : G.Wide
  · exact G.wide_auxiliary_scales wide
  by_cases interval : G.IsInterval
  · exact G.interval_auxiliary_scales interval
  exact G.nonwide_auxiliary_scales wide interval

/-- The strict band inequality in Lemma 4.15. -/
theorem Diagram.wide_band_margin (G : Diagram) (wide : G.Wide) :
    (4/π)*log 2 < G.band+G.tailCorrection :=
  G.band_margin_of_thresholds (G.wide_band_of_auxiliary wide auxiliaryScaleBounds_proved)

theorem wideBisectionBound_proved : WideBisectionBound :=
  wideBisection_of_band fun G wide => (G.wide_band_margin wide).le

theorem Diagram.interval_tail_zero (G : Diagram) (intv : G.IsInterval) : G.tail=0 := by
  have e (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : G.layer t=0 := by
    have tp : 0<t := zero_lt_one.trans ht
    rw [Diagram.layer,integral_sub (G.integrable_logLayer tp) (intervalLayer_formula tp).1]
    exact sub_eq_zero.mpr (G.interval_logLayer intv tp)
  unfold Diagram.tail
  simpa using setIntegral_congr_fun (μ := volume) measurableSet_Ioi e

/-- For Theorem 4.1 only pointwise strict energy is needed on the
remaining diagrams. The proved bisection inequality propagates their
tail bound to every diagram, including wide diagrams with simple rays. -/
theorem positive_of_nonwide_estimates
    (tail : ∀ G : Diagram,¬G.Wide → ¬G.IsInterval → -(1/14) ≤ G.tail)
    (positive : ∀ G : Diagram,¬G.Wide → ¬G.IsInterval → G.sqMahler<7/4 → 0<G.energy) :
    ∀ G : Diagram,¬G.IsInterval → 0<G.energy := by
  have tail_all : ∀ G : Diagram,-(1/14) ≤ G.tail := by
    apply dyadic_induction_nonwide
    · intro G nw
      by_cases intv : G.IsInterval
      · rw [G.interval_tail_zero intv]; norm_num
      · exact tail G nw intv
    · intro G wide l r; linarith only [l,r,wideBisectionBound_proved G wide]
  obtain ⟨margin,mp,low⟩ := wideLowBound_proved
  intro G noninterval
  by_cases wide : G.Wide
  · have h : 0<π*G.energy := by linarith only [mp,low G wide,tail_all G,G.low_add_tail]
    exact pos_of_mul_pos_right h pi_pos.le
  · by_cases small : G.sqMahler<7/4
    · exact positive G wide noninterval small
    · have lo := G.low_of_seven_quarters (by linarith only [small])
      have h : 0<π*G.energy := by linarith only [lo,tail_all G,G.low_add_tail]
      exact pos_of_mul_pos_right h pi_pos.le

end Littlewood.Diagrams
