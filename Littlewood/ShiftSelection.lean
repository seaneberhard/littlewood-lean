module

public import Littlewood.HeavyDamping
public import Littlewood.DifferenceCutoff

@[expose] public section

/-! Conditioning one independent shift, and choosing a single tuple that
retains integer energy, damps the heavy classes and meets a correlation budget. -/
noncomputable section
open MeasureTheory Finset Set
namespace Littlewood

theorem integral_condition_shift {k : ℕ} (p : Fin (k+1) → PMF ℤ) (i : Fin (k+1))
    {F : (Fin (k+1) → ℤ) → ℝ} (hF : Integrable F (shiftProductLaw p)) :
    (∫ h, F h ∂shiftProductLaw p) =
      ∫ r, ∫ n, F (i.insertNth n r) ∂(p i).toMeasure ∂shiftProductLaw (fun j => p (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℤ) i
  have h := (measurePreserving_piFinSuccAbove (fun j => (p j).toMeasure) i).symm e
  unfold shiftProductLaw
  rw [← h.integral_comp' F]
  exact integral_prod_symm (F ∘ e.symm) ((h.integrable_comp_emb e.symm.measurableEmbedding).mpr hF)

private theorem markov_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : ∀ x, 0 ≤ F x) (hi : Integrable F μ) {d : ℝ} (hd : 0 ≤ d)
    (h : (∫ x, F x ∂μ) ≤ d/4) : μ.real {x | d < F x} ≤ 1/4 := by
  rcases hd.eq_or_lt with rfl | hpos
  · have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hF) hi).mp
      (le_antisymm (by simpa using h) (integral_nonneg hF))
    have hm : μ {x | 0 < F x} = 0 := by
      have hle : ∀ᵐ x ∂μ, F x ≤ 0 := hz.mono fun _ hx => le_of_eq hx
      simpa only [not_le] using ae_iff.mp hle
    simp [Measure.real,hm]
  · have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF) hi d
    apply (measureReal_mono (show {x | d < F x} ⊆ {x | d ≤ F x} from fun x hx => le_of_lt (show d < F x from hx))).trans
    exact (mul_le_mul_iff_right₀ hpos).mp (by linarith only [hm,h] : d*μ.real {x | d ≤ F x} ≤ d*(1/4))

theorem choose_with_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W D Z : Ω → ℝ) {t d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hW : μ.real {x | W x ≤ t} ≤ 1/4) (hD : ∀ x, 0 ≤ D x) (hZ : ∀ x, 0 ≤ Z x)
    (hDi : Integrable D μ) (hZi : Integrable Z μ)
    (hDa : (∫ x, D x ∂μ) ≤ d/4) (hZa : (∫ x, Z x ∂μ) ≤ z/4) :
    ∃ x, t < W x ∧ D x ≤ d ∧ Z x ≤ z := by
  by_contra! h
  let A := {x | W x ≤ t}
  let B := {x | d < D x}
  let C := {x | z < Z x}
  have hc : univ ⊆ (A ∪ B) ∪ C := by
    intro x _
    by_cases hw : W x ≤ t
    · exact Or.inl (Or.inl hw)
    by_cases hlong : d < D x
    · exact Or.inl (Or.inr hlong)
    exact Or.inr (h x (lt_of_not_ge hw) (le_of_not_gt hlong))
  have H := (measureReal_mono (μ := μ) hc).trans (measureReal_union_le _ _)
  rw [probReal_univ] at H
  have hAB := measureReal_union_le (μ := μ) A B
  linarith only [H,hAB,hW,markov_quarter hD hDi hd hDa,markov_quarter hZ hZi hz hZa]

def diffEnergy (A : Finset ℤ) (H : List ℤ) :=
  ∑ i ∈ diffFrequencies A H, ((differences H (indicator A) i:ℤ):ℝ)^2

def dampedEnergy {k : ℕ} (Y : Fin k → Torus → ℂ) (h : Fin k → ℤ) :=
  ∑ i, ∫ y, ‖multiplier (List.ofFn h) y*Y i y‖^2 ∂torusHaar

private theorem damping_integrable {k : ℕ} (p : Fin k → PMF ℤ) (Y : Fin k → Torus → ℂ)
    (hY : ∀ i, MemLp (Y i) 2 torusHaar) : Integrable (dampedEnergy Y) (shiftProductLaw p) := by
  apply integrable_finsetSum
  intro i _
  apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable
    ((2^k:ℝ)^2 * ∫ y, ‖Y i y‖^2 ∂torusHaar) ?_).integrable le_rfl
  apply ae_of_all; intro h
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hY i).integrable_norm_pow (p := 2) (by decide)).const_mul _)
  apply ae_of_all; intro y
  change ‖multiplier (List.ofFn h) y*Y i y‖^2 ≤ (2^k:ℝ)^2*‖Y i y‖^2
  rw [norm_mul,mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using multiplier_bound (List.ofFn h) y) 2

/-- The two remaining probabilistic inputs are the small-energy event and
an expected correlation budget. Heavy damping follows from the shift law. -/
theorem choose_shift_tuple {k : ℕ} (A : Finset ℤ) (p : Fin k → PMF ℤ) (Y : Fin k → Torus → ℂ)
    (Q : Fin k → Set Torus) (hY : ∀ i, MemLp (Y i) 2 torusHaar) (hs : ∀ i, Function.support (Y i) ⊆ Q i)
    {ε t d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (ha : ∀ i y, y ∈ Q i → 1-ε ≤ (shiftTransform (p i) y).re)
    (hb : (4^(k-1)*(2*ε))*(∑ i, ∫ y, ‖Y i y‖^2 ∂torusHaar) ≤ d/4)
    (hW : (shiftProductLaw p).real {h | diffEnergy A (List.ofFn h) ≤ t} ≤ 1/4)
    (Z : (Fin k → ℤ) → ℝ) (hZ : ∀ h, 0 ≤ Z h) (hZi : Integrable Z (shiftProductLaw p))
    (hZa : (∫ h, Z h ∂shiftProductLaw p) ≤ z/4) :
    ∃ h, t < diffEnergy A (List.ofFn h) ∧ dampedEnergy Y h ≤ d ∧ Z h ≤ z :=
  choose_with_energy _ _ Z hd hz hW (fun _ => sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hZ
    (damping_integrable p Y hY) hZi ((expected_heavy_damping p Y Q hY hs ha).trans hb) hZa

end Littlewood
