module

public import Littlewood.IntegerInverse

@[expose] public section

/-! Lemma 2.21 on an arbitrary probability space, with the error
expressed as the energy of the actual difference of integer vectors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Littlewood

theorem coeffApprox_iff_energy {a : Coefficients} {P : ProgressionSum} {D : ℝ} :
    coeffApprox a P D ↔ coeffEnergy (a-progressionCoeffs P) ≤ D := by
  constructor
  · intro h; simpa only [coeffEnergy,Finsupp.sub_apply,Int.cast_sub,progressionCoeffs_apply] using h (a-progressionCoeffs P).support
  · intro h F; simpa only [Finsupp.sub_apply,Int.cast_sub,progressionCoeffs_apply] using (coeffEnergy_partial (a-progressionCoeffs P) F).trans h

theorem independent_integer_differences (k : ℕ) {L Λ r : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hr : 0 < r) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (a : Coefficients)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Fin k → Ω → ℤ),
    (∀ i, AEMeasurable (h i) μ) → iIndepFun h μ → (∀ i x, μ.real {ω | h i ω = x} ≤ L/t) →
    r ≤ μ.real {ω | coeffEnergy (coeffDiffs (List.ofFn (fun i => h i ω)) a) ≤ Λ*t} →
    ∃ P : ProgressionSum, P.length ≤ C ∧ coeffEnergy (a-progressionCoeffs P) ≤ C*t := by
  classical
  obtain ⟨C,t₀,main⟩ := random_integer_inverse k hL hΛ hr
  refine ⟨C,t₀,?_⟩; intro t h₀ ht a Ω _ μ _ h hm hind ha hprob
  letI (i : Fin k) : IsProbabilityMeasure (μ.map (h i)) := isProbabilityMeasure_map (hm i)
  let p (i : Fin k) := (μ.map (h i)).toPMF
  have marg (i : Fin k) : (p i).toMeasure = μ.map (h i) := Measure.toPMF_toMeasure _
  have mass (i : Fin k) (x : ℤ) : (p i).toMeasure.real {x} ≤ L/t := by
    rw [marg,Measure.real,Measure.map_apply_of_aemeasurable (hm i) (measurableSet_singleton x)]
    exact ha i x
  have joint : μ.map (fun ω i => h i ω) = shiftProductLaw p := by
    unfold shiftProductLaw; simp_rw [marg]; exact (iIndepFun_iff_map_fun_eq_pi_map hm).mp hind
  obtain ⟨P,hP,hE⟩ := main t h₀ ht a p mass (by
    rw [← joint,Measure.real,Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ hm) (Set.to_countable _).measurableSet]
    exact hprob)
  exact ⟨P,hP,coeffApprox_iff_energy.mp hE⟩

end Littlewood
