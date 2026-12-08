module

public import Littlewood.GapFromDiagrams
public import Littlewood.WideDiagrams

@[expose] public section

/-! Assembly of Proposition 4.9 from the estimates in Lemmas 4.11,
4.14 and 4.15. The two-torus mean of the logarithmic difference
is integrated in scale, as in the absolutely convergent identity (4.2). -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood.Diagrams

def Diagram.layer (G : Diagram) (t : ℝ) : ℝ :=
  ∫ x,kernel ‖G.eval x‖ t-kernel ‖intervalModel x‖ t ∂productHaar Bool

def Diagram.low (G : Diagram) : ℝ := ∫ t in Ioc (0:ℝ) 1,G.layer t

def Diagram.tail (G : Diagram) : ℝ := ∫ t in Ioi (1:ℝ),G.layer t

theorem Diagram.low_add_tail (G : Diagram) : G.low+G.tail=π*G.energy := by
  have it : IntegrableOn G.layer (Ioi 0) := G.layer_energy.1.integral_prod_right
  have a : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have b : Ioi (1:ℝ) ⊆ Ioi 0 := fun _ h => lt_trans (by norm_num : (0:ℝ)<1) h
  have parts : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
    ext t; simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact lt_trans zero_lt_one h
    · intro h; rcases le_or_gt t 1 with ht|ht
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr ht
  have disj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  rw [Diagram.low,Diagram.tail,← setIntegral_union disj measurableSet_Ioi (it.mono_set a) (it.mono_set b),parts]
  exact G.layer_energy.2

/-- The two conclusions of the simple-ray estimate (Lemma 4.11). -/
def SimpleRayBounds : Prop :=
  (∀ G : Diagram,G.SimpleRays → -(1/14) ≤ G.tail) ∧
    ∃ c : ℝ,0<c ∧ ∀ G : Diagram,G.SimpleRays → ¬G.IsInterval → c ≤ G.energy

/-- The low scales in Lemma 4.14. -/
def WideLowBound : Prop :=
  ∃ c : ℝ,0<c ∧ ∀ G : Diagram,G.Wide → 1/14+c ≤ G.low

/-- The tail comparison on wide diagrams from Lemma 4.15. -/
def WideBisectionBound : Prop :=
  ∀ G : Diagram,G.Wide → ((G.part 0).tail+(G.part 1).tail)/2 ≤ G.tail

theorem uniform_diagram_gap (simple : SimpleRayBounds) (low : WideLowBound) (bisect : WideBisectionBound) :
    ∃ c : ℝ,0<c ∧ ∀ G : Diagram,¬G.IsInterval → c ≤ G.energy := by
  obtain ⟨tail,c,hc,gap⟩ := simple
  obtain ⟨margin,hmargin,hlo⟩ := low
  have ht := tail_lower_of_bisection Diagram.tail (-(1/14)) tail (fun G ns => bisect G (G.wide_of_not_simple ns))
  refine ⟨min c (margin/π),lt_min hc (div_pos hmargin pi_pos),?_⟩
  intro G noninterval
  by_cases hs : G.SimpleRays
  · exact (min_le_left ..).trans (gap _ hs noninterval)
  · apply (min_le_right ..).trans; apply (div_le_iff₀ pi_pos).mpr
    have hl := hlo _ (G.wide_of_not_simple hs)
    linarith only [hl,ht G,G.low_add_tail]

theorem diagram_energy_rigidity (simple : SimpleRayBounds) (low : WideLowBound) (bisect : WideBisectionBound) (G : Diagram) :
    0 ≤ G.energy ∧ (G.energy=0 ↔ G.IsInterval) := by
  obtain ⟨c,pos,h⟩ := uniform_diagram_gap simple low bisect
  by_cases interval : G.IsInterval
  · simp [G.interval_energy_zero interval,interval]
  · have positive := pos.trans_le (h _ interval)
    exact ⟨positive.le,iff_of_false (ne_of_gt positive) interval⟩

theorem exact_gap_of_scale_bounds (gr : PrimeGreenRuzsa) (simple : SimpleRayBounds) (low : WideLowBound)
    (bisect : WideBisectionBound) : ExactGap := by
  obtain ⟨c,pos,hu⟩ := uniform_diagram_gap simple low bisect
  exact exact_gap_of_diagram_positivity gr fun G h => pos.trans_le (hu G h)

end Littlewood.Diagrams
