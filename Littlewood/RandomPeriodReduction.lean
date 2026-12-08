module

public import Littlewood.PeriodFrame
public import Littlewood.CoefficientDifferences

@[expose] public section

/-! Remove one random shift, uniformly for an arbitrary collection of
integer functions. In the large-support case it becomes a single
deterministic direction valid on a positive-probability set of fibers. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

theorem large_shift_sections {k : ℕ} (p : Fin (k+1) → PMF ℤ) (W : Set (Fin (k+1) → ℤ))
    {r : ℝ} (hr : 0 ≤ r) (hW : r ≤ (shiftProductLaw p).real W) :
    r/2 ≤ (shiftProductLaw (fun j => p j.succ)).real
      {w | r/2 ≤ (p 0).toMeasure.real {s | Fin.cons s w ∈ W}} := by
  classical
  let ν := shiftProductLaw (fun j => p j.succ)
  let S (w : Fin k → ℤ) := {s : ℤ | Fin.cons s w ∈ W}
  let m (w : Fin k → ℤ) := (p 0).toMeasure.real (S w)
  let G := {w : Fin k → ℤ | r/2 ≤ m w}
  have hmeas : MeasurableSet W := (Set.to_countable _).measurableSet
  have hG : MeasurableSet G := (Set.to_countable _).measurableSet
  have hf : Integrable (W.indicator (1 : (Fin (k+1) → ℤ) → ℝ)) (shiftProductLaw p) :=
    (integrable_const _).indicator hmeas
  have hz (w : Fin k → ℤ) : ∫ s, W.indicator (1 : (Fin (k+1) → ℤ) → ℝ) (Fin.cons s w) ∂(p 0).toMeasure = m w := by
    have e (s : ℤ) : W.indicator (1 : (Fin (k+1) → ℤ) → ℝ) (Fin.cons s w) = (S w).indicator 1 s := by
      by_cases h : Fin.cons s w ∈ W <;> simp [Set.indicator,S,h]
    simp_rw [e]; exact integral_indicator_one (Set.to_countable _).measurableSet
  have he := integral_condition_shift p 0 hf
  simp only [Fin.insertNth_zero',Fin.succAbove_zero,hz,integral_indicator_one hmeas] at he
  have hpoint (w : Fin k → ℤ) : m w ≤ 1 := by
    simpa using measureReal_mono (μ := (p 0).toMeasure) (Set.subset_univ (S w))
  have hi : Integrable m ν := (MemLp.of_bound (p := 1) (measurable_of_countable m).aestronglyMeasurable 1
    (ae_of_all _ (fun w => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact hpoint w))).integrable le_rfl
  have hbound (w : Fin k → ℤ) : m w ≤ r/2+G.indicator (1 : (Fin k → ℤ) → ℝ) w := by
    by_cases h : w ∈ G
    · simp [h]; linarith [hpoint w]
    · simp [h]; exact le_of_lt (lt_of_not_ge h)
  have H := integral_mono hi ((integrable_const _).add ((integrable_const _).indicator hG)) hbound
  change (∫ w, m w ∂ν) ≤ ∫ w, r/2 + G.indicator (1 : (Fin k → ℤ) → ℝ) w ∂ν at H
  have hgi : Integrable (G.indicator (1 : (Fin k → ℤ) → ℝ)) ν := (integrable_const _).indicator hG
  rw [integral_add (f := fun _ => r/2) (g := G.indicator (1 : (Fin k → ℤ) → ℝ)) (integrable_const _) hgi,integral_const,integral_indicator_one hG] at H
  change r/2 ≤ ν.real G
  simp only [probReal_univ,one_smul] at H
  change (shiftProductLaw p).real W = ∫ w, m w ∂ν at he
  linarith only [he,H,hW]

theorem dense_section (μ : Measure ℤ) [IsProbabilityMeasure μ] (S : Set ℤ)
    {r L t : ℝ} (hL : 0 < L) (ht : 0 < t) (ha : ∀ x, μ.real {x} ≤ L/t) (hm : r ≤ μ.real S) :
    ∃ F : Finset ℤ, (F : Set ℤ) ⊆ S ∧ (r/L)*t ≤ F.card := by
  classical
  by_cases hf : S.Finite
  · have h := atom_bound_finset μ ha hf.toFinset
    rw [hf.coe_toFinset] at h
    refine ⟨_,hf.coe_toFinset.subset,?_⟩
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hL).mpr
    apply (le_div_iff₀ ht).mp; rw [mul_div_assoc]; exact hm.trans h
  · obtain ⟨F,hF,he⟩ := (show S.Infinite from hf).exists_subset_card_eq ⌈(r/L)*t⌉₊
    exact ⟨F,hF,he ▸ Nat.le_ceil _⟩

/-- Elimination of the first random coordinate in the strengthened induction
of Lemma 2.21. The same output step works for all remaining indices i. -/
theorem remove_random_period {L Λ r : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hr : 0 < r) :
    ∃ Λ' r' t₀ : ℝ, 0 < Λ' ∧ 0 < r' ∧ ∀ t : ℝ, t₀ ≤ t → 0 < t →
    ∀ (k : ℕ) (I : Type) (v : (Fin k → ℤ) → I → Coefficients) (p : Fin (k+1) → PMF ℤ),
    (∀ x, (p 0).toMeasure.real {x} ≤ L/t) →
    r ≤ (shiftProductLaw p).real {h | ∀ i, coeffEnergy (coeffDiff (h 0) (v (fun j => h j.succ) i)) ≤ Λ*t} →
    r' ≤ (shiftProductLaw (fun j => p j.succ)).real {w | ∀ i, coeffEnergy (v w i) ≤ Λ'*t} ∨
    ∃ q : ℕ, 0 < q ∧ r' ≤ (shiftProductLaw (fun j => p j.succ)).real
      {w | ∀ i (z : ℤ), |(z:ℝ)| ≤ t → coeffEnergy (coeffDiff (z*q) (v w i)) ≤ Λ'*t} := by
  classical
  let c := (r/2)/L
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M,K,b,hM,_,main⟩ := approximate_periods hc hΛ
  obtain ⟨N,u₀,steps⟩ := finite_popular_steps (K := K) (show 0 < r/2 by positivity) hL
  let Λ' := max (2*(⌈4*M/c⌉₊:ℝ)^2*Λ) ((2*b:ℝ)^2*Λ)+1
  let r' := (r/2)/(N+1:ℝ)
  have hΛ' : 0 < Λ' := by dsimp [Λ']; have := le_max_right (2*(⌈4*M/c⌉₊:ℝ)^2*Λ) ((2*b:ℝ)^2*Λ); positivity
  have hr' : 0 < r' := by dsimp [r']; positivity
  refine ⟨Λ',r',max u₀ (max 1 (2/c)),hΛ',hr',?_⟩
  intro t ht₀ ht k I v p hatom hgood
  let μ := (p 0).toMeasure
  let ν := shiftProductLaw (fun j => p j.succ)
  let S (w : Fin k → ℤ) := {s : ℤ | ∀ i, coeffEnergy (coeffDiff s (v w i)) ≤ Λ*t}
  let G := {w : Fin k → ℤ | r/2 ≤ μ.real (S w)}
  have hG : r/2 ≤ ν.real G := by
    simpa [S,G,μ,ν] using large_shift_sections p _ hr.le hgood
  obtain ⟨D,hDN,Hsteps⟩ := steps t ((le_max_left ..).trans ht₀) ht μ hatom
  let small := {w : Fin k → ℤ | ∀ i, coeffEnergy (v w i) ≤ Λ'*t}
  let good (q : ℕ) := {w : Fin k → ℤ | 0 < q ∧ ∀ i (z : ℤ), |(z:ℝ)| ≤ t → coeffEnergy (coeffDiff (z*q) (v w i)) ≤ Λ'*t}
  have hsmall : 2*(⌈4*M/c⌉₊:ℝ)^2*Λ ≤ Λ' := by dsimp [Λ']; linarith [le_max_left (2*(⌈4*M/c⌉₊:ℝ)^2*Λ) ((2*b:ℝ)^2*Λ)]
  have hlarge : (2*b:ℝ)^2*Λ ≤ Λ' := by dsimp [Λ']; linarith [le_max_right (2*(⌈4*M/c⌉₊:ℝ)^2*Λ) ((2*b:ℝ)^2*Λ)]
  have h₀ := (le_max_right u₀ (max 1 (2/c))).trans ht₀
  have ht₁ := (le_max_left 1 (2/c)).trans h₀
  have hct := (div_le_iff₀ hc).mp ((le_max_right 1 (2/c)).trans h₀)
  have cover : G ⊆ small ∪ ⋃ q ∈ D, good q := by
    intro w hw
    have hs := dense_section μ (S w) hL ht hatom hw
    have applyPeriod (i : I) := main t ht₁ (by linarith) (v w i) (v w i).support (S w)
      (fun j => Finsupp.mem_support_iff) hs (fun s h => (coeffDiff_energy s _).ge.trans (h i))
    by_cases h : ∀ i, ((v w i).support.card:ℝ) ≤ M*t
    · exact Or.inl (fun i => ((applyPeriod i).2 M (h i)).trans (mul_le_mul_of_nonneg_right hsmall ht.le))
    push_neg at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨P,hP,hLen,hz⟩ := (applyPeriod i).1 hi
    have hstep := Hsteps P hLen (hw.trans (measureReal_mono hP))
    apply Or.inr; apply Set.mem_iUnion₂.mpr; refine ⟨P.step,hstep,P.step_pos,?_⟩
    intro j z hbound
    have H := signed_shift_energy_bound (a := v w j) (mul_nonneg hΛ.le ht.le) (fun s (hs : s ∈ S w) => hs j) b _ (hz z hbound)
    exact H.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlarge ht.le)
  by_contra! hnone
  have hs : ν.real small < r' := hnone.1
  have hq (q : ℕ) : ν.real (good q) < r' := by
    by_cases pos : 0 < q
    · apply lt_of_le_of_lt (measureReal_mono (fun w (hw : w ∈ good q) => hw.2)) (hnone.2 q pos)
    · have he : good q = ∅ := by ext; simp [good,pos]
      simpa [he] using hr'
  have H := (measureReal_mono (μ := ν) cover).trans (measureReal_union_le _ _)
  have hu := measureReal_biUnion_finset_le (μ := ν) D good
  have hh := sum_le_sum (fun q (_ : q ∈ D) => (hq q).le)
  simp only [sum_const,nsmul_eq_mul] at hh
  have hnr := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ N by exact_mod_cast hDN) hr'.le
  have he : ((N:ℝ)+1)*r' = r/2 := by dsimp [r']; field_simp; ring
  linarith only [H,hu,hh,hnr,he,hs,hG]

end Littlewood
