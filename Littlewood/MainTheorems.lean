module

public import Littlewood.GreenRuzsaProof
public import Littlewood.InverseTheorem
public import Littlewood.StrongAsymptotic
public import Littlewood.GapFromDiagrams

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

end Littlewood
