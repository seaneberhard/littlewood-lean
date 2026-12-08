module

public import Littlewood.GreenRuzsaProof
public import Littlewood.InverseTheorem
public import Littlewood.StrongAsymptotic
public import Littlewood.GapFromDiagrams
public import Littlewood.SimpleRayBounds

@[expose] public section

namespace Littlewood

/-- Conjecture 1.2, the inverse Littlewood theorem. -/
theorem inverseLittlewood : InverseLittleO :=
  inverseLittlewood_of_greenRuzsa primeGreenRuzsa

/-- Conjecture 1.1, the asymptotic strong Littlewood theorem. -/
theorem strongAsymptotic : StrongAsymptotic :=
  strongAsymptotic_of_primeGreenRuzsa primeGreenRuzsa

/-- Pointwise strict positivity in Proposition 4.9 suffices for Theorem 4.1. -/
theorem exactGap_of_positive_diagrams
    (positive : ∀ G : Diagrams.Diagram, ¬G.IsInterval → 0 < G.energy) : ExactGap :=
  exact_gap_of_diagram_positivity primeGreenRuzsa positive

/-- Theorem 4.1 with the remaining simple-ray and wide-face estimates explicit. -/
theorem exactGap_of_remaining_faces (simple : Diagrams.SimpleRayBounds)
    (low : Diagrams.RemainingFaceLow) (band : Diagrams.RemainingFaceBand) : ExactGap := by
  obtain ⟨c,pos,bound⟩ := Diagrams.uniform_gap_of_remaining_faces simple low band
  exact exactGap_of_positive_diagrams fun G h => pos.trans_le (bound G h)

/-- Theorem 4.1 with the model cases of Proposition 4.13 discharged. -/
theorem exactGap_of_model_estimates (simple : Diagrams.SimpleRayBounds)
    (low : Diagrams.EqualChordLowEstimate) (aux : Diagrams.AuxiliaryScaleBounds) : ExactGap := by
  obtain ⟨c,pos,bound⟩ := Diagrams.uniform_gap_of_model_estimates simple low aux
  exact exactGap_of_positive_diagrams fun G h => pos.trans_le (bound G h)

/-- Lemma 4.11 alone implies Theorem 4.1. -/
theorem exactGap_of_simple_rays (simple : Diagrams.SimpleRayBounds) : ExactGap :=
  exactGap_of_model_estimates simple Diagrams.equalChordLowEstimate_proved
    Diagrams.auxiliaryScaleBounds_proved

/-- It suffices to prove the tail bound of Lemma 4.11 on nonwide noninterval diagrams. -/
theorem exactGap_of_nonwide_tail
    (tail : ∀ G : Diagrams.Diagram, ¬G.Wide → ¬G.IsInterval → -(1/14) ≤ G.tail) : ExactGap :=
  exactGap_of_positive_diagrams fun G ni => (by positivity : (0:ℝ)<31/(42000*Real.pi)).trans_le
    (Diagrams.uniform_gap_of_nonwide_tail tail G ni)

/-- Theorem 4.1. Every sufficiently large nonprogression has a uniform
positive excess over the interval of the same cardinality. -/
theorem exactGap : ExactGap :=
  exactGap_of_positive_diagrams fun G ni => (by positivity : (0:ℝ)<31/(42000*Real.pi)).trans_le
    (G.noninterval_energy_gap ni)

/-- Corollary 4.2, including all equality cases. -/
theorem exactMinimum :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A : Finset ℤ, N₀ ≤ A.card →
      fourierL1 (interval A.card) ≤ fourierL1 A ∧
        (fourierL1 (interval A.card) = fourierL1 A ↔ IsProgression A) := by
  obtain ⟨N,hN⟩ := exact_minimum_of_gap exactGap
  exact ⟨max 1 N,le_max_left ..,fun A hA => hN A ((le_max_right ..).trans hA)⟩

end Littlewood
