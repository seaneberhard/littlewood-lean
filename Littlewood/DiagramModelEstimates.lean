module

public import Littlewood.DiagramInteriorBand

@[expose] public section

/-! Closing the wide-diagram band estimate from the two auxiliary scales
in Lemma 4.16. All interior-term and complementary-chord cases are proved. -/
noncomputable section
open Real
namespace Littlewood.Diagrams

/-- The two single-scale lower bounds from Lemma 4.16. -/
def AuxiliaryScaleBounds : Prop :=
  ∀ H : Diagram, 1.85 ≤ H.regularizedMahler (1/4) ∧ 3.2 ≤ H.regularizedMahler 1

private theorem direct_chords {P Q : SignedFace} (e : Bool)
    (law : (chordModel e).Law (fun v => ‖P.value v‖) (fun v => ‖Q.value v‖)) : ChordFaces P Q e := by
  obtain ⟨τ,mp,x|x⟩ := law
  · refine ⟨τ,mp,fun v => Or.inl ?_⟩; cases e <;> exact x v
  · refine ⟨τ,mp,fun v => Or.inr ?_⟩; cases e <;> exact x v

private theorem low_of_model {G : Diagram} {m : FaceModel}
    (signal : ∀ {T : ℝ},0<T → m.signal T ≤ G.regularizedMahler T) :
    m.squaredMaximum ≤ G.sqMahler :=
  G.mahler_floor_of_signals (continuous_const.sub (fourier 1).continuous).norm m.other_continuous
    (fun _ => norm_nonneg _) (fun v => by cases m <;> simp [FaceModel.other,norm_nonneg]) signal

/-- For an actual wide diagram the only use of Lemma 4.16 is on the
auxiliary diagram in the direct equal-chord or chord-and-one case. -/
theorem Diagram.wide_band_of_auxiliary (G : Diagram) (wide : G.Wide) (aux : AuxiliaryScaleBounds) :
    2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler) := by
  by_cases large : 2.95 ≤ G.sqMahler
  · exact Or.inr ⟨G.band_mahler_cutoffs.1 large,by linarith only [large]⟩
  obtain ⟨P,Q,H,terms,comp⟩ := G.wide_edge_comparison wide
  rcases P.model_alternative Q terms with ⟨m,law⟩|⟨m,model⟩
  · cases m with
    | chordOne =>
      have pair := direct_chords false law
      exact Or.inr ⟨(comp.chord_band pair (aux H).2).le,comp.chord_one_mahler pair⟩
    | equalChords =>
      exact Or.inl (comp.chord_band (direct_chords true law) (aux H).1).le
    | complementary =>
      obtain ⟨τ,_,ord⟩ := law
      apply Or.inl (comp.spread_bounds ?_).2.le
      intro v
      have eq := complementary_chord_squares (fourier 1 (τ v)) (norm_character ..)
      rcases ord with o|o <;> obtain ⟨a,b⟩ := o v <;> dsimp only at a b
      · rw [a,b]; exact eq.symm.le
      · rw [a,b,add_comm]; exact eq.symm.le
  · have signal {T : ℝ} (ht : 0<T) : m.signal T ≤ G.regularizedMahler T := by
      apply (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (model ht |>.trans ?_)
      exact (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (comp.positive_floor ht)
    cases m with
    | chordOne =>
      exact Or.inr ⟨(comp.interior_band false model).le,FaceModel.chordOne_maximum.trans (low_of_model signal)⟩
    | equalChords => exact Or.inl (comp.interior_band true model).le
    | complementary =>
      apply Or.inl (G.band_of_spread_signal (continuous_const.sub (fourier 1).continuous).norm
        FaceModel.complementary.other_continuous (fun v => (complementary_chord_squares _ (norm_character 1 v)).symm.le) signal).le

/-- The uniform part of Proposition 4.9 reduced to the simple rays, one
fixed scalar integral, and the two auxiliary scales. -/
theorem uniform_gap_of_model_estimates (simple : SimpleRayBounds) (low : EqualChordLowEstimate)
    (aux : AuxiliaryScaleBounds) : ∃ c : ℝ,0<c ∧ ∀ G : Diagram, ¬G.IsInterval → c ≤ G.energy := by
  apply uniform_diagram_gap simple (wide_low_of_equal_chord low)
  exact wideBisection_of_band fun G wide => (G.band_margin_of_thresholds (G.wide_band_of_auxiliary wide aux)).le

end Littlewood.Diagrams
