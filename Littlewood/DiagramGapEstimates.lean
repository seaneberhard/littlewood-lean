module

public import Littlewood.DiagramChordBand

@[expose] public section

/-! The outstanding wide-diagram estimates after the exposed-face comparison,
the direct chord cases, and the two-point band bound. -/
noncomputable section
open Real
namespace Littlewood.Diagrams

/-- The low-scale estimate is only needed below 7/4, after excluding a
chord paired with one and any pair whose squared moduli sum to at least four everywhere. -/
def RemainingFaceLow : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ (G H : Diagram) (P Q : SignedFace),
    G.Wide → 2 ≤ Q.poly.support.card → FaceComparison G H P Q → G.sqMahler<1.75 →
    (∃ v, ‖P.value v‖^2+‖Q.value v‖^2<4) → ¬ChordFaces P Q false → 1/14+c ≤ G.low

/-- The band estimate is only needed below 2.95. For a direct chord
pair, the auxiliary squared-scale lower bound already suffices. -/
def RemainingFaceBand : Prop :=
  ∀ (G H : Diagram) (P Q : SignedFace),
    G.Wide → 2 ≤ Q.poly.support.card → FaceComparison G H P Q → G.sqMahler<2.95 →
    (∃ v, ‖P.value v‖^2+‖Q.value v‖^2<4) →
    (∀ e : Bool, ChordFaces P Q e → H.regularizedMahler (Quadrature.correction e true)<Quadrature.extra e) →
    2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler)

theorem Diagram.low_of_seven_quarters (G : Diagram) (large : 1.75 ≤ G.sqMahler) :
    1/14+1/1000 < G.low := by
  have a := log_le_log (by norm_num : (0:ℝ)<1.75) large
  have b := log_le_log (by norm_num : (0:ℝ)<2.75) (show 2.75 ≤ G.sqMahler+1 by linarith only [large])
  linarith only [low_seven_quarters_margin,G.low_mahler_bound,a,b]

theorem uniform_gap_of_remaining_faces (simple : SimpleRayBounds)
    (low : RemainingFaceLow) (band : RemainingFaceBand) :
    ∃ c : ℝ,0<c ∧ ∀ G : Diagram, ¬G.IsInterval → c ≤ G.energy := by
  classical
  obtain ⟨c,pos,lo⟩ := low
  apply uniform_gap_of_remaining_estimates simple
  · refine ⟨min c (1/1000),lt_min pos (by norm_num),?_⟩
    intro G wide _
    by_cases large : 1.75 ≤ G.sqMahler
    · exact (add_le_add_right (min_le_right ..) _).trans (G.low_of_seven_quarters large).le
    obtain ⟨P,Q,H,two,comp⟩ := G.wide_edge_comparison wide
    by_cases all : ∀ v,4 ≤ ‖P.value v‖^2+‖Q.value v‖^2
    · linarith only [(comp.spread_bounds all).1,lt_of_not_ge large]
    by_cases mixed : ChordFaces P Q false
    · linarith only [comp.chord_one_mahler mixed,lt_of_not_ge large]
    push_neg at all
    exact (add_le_add_right (min_le_left ..) _).trans (lo G H P Q wide two comp (lt_of_not_ge large) all mixed)
  · intro G wide _
    by_cases large : 2.95 ≤ G.sqMahler
    · exact Or.inr ⟨G.band_mahler_cutoffs.1 large,by linarith only [large]⟩
    obtain ⟨P,Q,H,two,comp⟩ := G.wide_edge_comparison wide
    by_cases all : ∀ v,4 ≤ ‖P.value v‖^2+‖Q.value v‖^2
    · exact Or.inl (comp.spread_bounds all).2.le
    by_cases boost : ∃ e : Bool, ChordFaces P Q e ∧ Quadrature.extra e ≤ H.regularizedMahler (Quadrature.correction e true)
    · obtain ⟨e,law,bound⟩ := boost
      have h := comp.chord_band law bound
      cases e
      · exact Or.inr ⟨h.le,comp.chord_one_mahler law⟩
      · exact Or.inl h.le
    push_neg at all
    exact band G H P Q wide two comp (lt_of_not_ge large) all
      (fun e law => lt_of_not_ge fun h => boost ⟨e,law,h⟩)

end Littlewood.Diagrams
