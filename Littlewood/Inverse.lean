module

public import Littlewood.Maximal
public import Littlewood.Scale
public import Littlewood.Progressions
public import Littlewood.Reductions

@[expose] public section

/-! Theorem 3.15 from the exact-exponential-sum case of Theorem 3.1.
The good scale is obtained here by the proved covering lemma. -/
noncomputable section
open Real Set MeasureTheory Filter Metric
namespace Littlewood

def density (A : Finset ℤ) (s : ℝ) : ℝ :=
  ∫ x in Ioc (0:ℝ) 1, kernel ‖fourierSum A x‖ s

abbrev positiveScaleMeasure : Measure ℝ := volume.restrict (Ioi (0:ℝ))

theorem density_integrable (A : Finset ℤ) : Integrable (density A) positiveScaleMeasure :=
  (integrable_kernel_prod (μ := volume.restrict (Ioc (0:ℝ) 1)) (fourierSum A)
    (continuous_fourierSum A).measurable (continuous_fourierSum A).integrableOn_Ioc).integral_prod_right

theorem density_nonneg (A : Finset ℤ) (s : ℝ) : 0 ≤ density A s :=
  integral_nonneg fun _ => kernel_nonneg _ _

theorem density_integral (A : Finset ℤ) : ∫ s, density A s ∂positiveScaleMeasure = π * fourierL1 A := by
  rw [← show ∫ s in Ioi (0:ℝ), scaleMass (volume.restrict (Ioc (0:ℝ) 1)) (fourierSum A) s / s =
    π * fourierL1 A from integral_scaleMass _ (continuous_fourierSum A).measurable
      (continuous_fourierSum A).integrableOn_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  exact (mul_div_cancel_left₀ _ (ne_of_gt hs)).symm

def logScaleMeasure (A : Finset ℤ) : Measure ℝ :=
  (positiveScaleMeasure.withDensity (fun s => ENNReal.ofReal (density A s))).map log

theorem logScaleMeasure_total (A : Finset ℤ) :
    logScaleMeasure A univ = ENNReal.ofReal (π * fourierL1 A) := by
  rw [logScaleMeasure, Measure.map_apply Real.measurable_log MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable A) (ae_of_all _ (density_nonneg A)),
    density_integral]

instance (A : Finset ℤ) : IsFiniteMeasure (logScaleMeasure A) :=
  ⟨by rw [logScaleMeasure_total]; exact ENNReal.ofReal_lt_top⟩

set_option maxHeartbeats 600000 in
/-- This identifies log-coordinate interval mass with the integral of H(s)/s
appearing in Definition 2.2. Endpoints are harmless for the density. -/
theorem logScaleMeasure_interval (A : Finset ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logScaleMeasure A).real (Icc (log a) (log b)) = ∫ s in Icc a b, density A s := by
  have he : (log ⁻¹' Icc (log a) (log b)) ∩ Ioi 0 = Icc a b := by
    ext x
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hx⟩
      exact ⟨(log_le_log_iff ha hx).mp h₁,(log_le_log_iff hx hb).mp h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨log_le_log ha h₁,log_le_log (ha.trans_le h₁) h₂⟩,ha.trans_le h₁⟩
  rw [Measure.real, logScaleMeasure, Measure.map_apply measurable_log measurableSet_Icc,
    withDensity_apply _ (measurable_log measurableSet_Icc)]
  simp only [positiveScaleMeasure, Measure.restrict_restrict (measurable_log measurableSet_Icc), he]
  have hi : IntegrableOn (density A) (Icc a b) := (IntegrableOn.mono_set (μ := (volume : Measure ℝ)) (t := Ioi 0) (s := Icc a b) (density_integrable A))
    (fun x hx => ha.trans_le hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg A)), ENNReal.toReal_ofReal
    (integral_nonneg (density_nonneg A))]

/-- Theorem 3.1 restricted to f equal to the Fourier sum. The local-average
condition is written without division. -/
def OneScaleReconstruction : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ ν : ℕ, 2 ≤ ν ∧ ∀ (A : Finset ℤ) (t : ℝ), A.Nonempty →
    (ν : ℝ) ≤ t →
    (∀ x y : ℝ, t/ν ≤ x → x < t → t < y → y ≤ ν*t →
      (∫ s in Icc x y, density A s) ≤ B * (log y - log x)) →
    ∃ P : ProgressionSum, admissible A.card ν P ∧ (errorEnergy A P : ℝ) ≤ ν*t

private theorem interval_bound {μ : Measure ℝ} {r a b B : ℝ} (h : GoodAt μ B r)
    (ha : a < r) (hb : r < b) : μ.real (Icc a b) ≤ B*(b-a) := by
  let c := (a+b)/2
  let d := (b-a)/2
  have hc : c-d = a := by dsimp [c,d]; ring
  have hd : c+d = b := by dsimp [c,d]; ring
  have hm : r ∈ ball c d := by rw [Real.ball_eq_Ioo, hc, hd]; exact ⟨ha,hb⟩
  have hh := h c d hm
  rw [Real.closedBall_eq_Icc, hc, hd] at hh
  convert hh using 1
  dsimp [d]
  ring

theorem powerInverse_of_reconstruction (hrec : OneScaleReconstruction) : PowerInverse := by
  intro K hK η hη _
  let B := 1 + 8*π*K/η
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity : 0 ≤ 8*π*K/η)
  have hBK : 8*π*K < B*η := by dsimp [B]; field_simp; nlinarith
  obtain ⟨ν,hν,h⟩ := hrec B hB
  have hv : (0:ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  obtain ⟨n, hn⟩ := exists_nat_ge (exp (4*log ν/η))
  refine ⟨max n ν, ?_⟩
  intro A hA hsmall
  have hN : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  by_cases hlarge : n < A.card
  · have hexp : exp (4*log ν/η) < A.card := hn.trans_lt (by exact_mod_cast hlarge)
    have hlen := (div_lt_iff₀ hη).mp ((Real.lt_log_iff_exp_lt hN).mpr hexp)
    have hlnν : 0 ≤ log ν := log_nonneg (by exact_mod_cast (show 1 ≤ ν by omega))
    have hlnN : 0 < log A.card := by nlinarith
    have hμ : (logScaleMeasure A).real univ = π*fourierL1 A := by
      rw [Measure.real, logScaleMeasure_total, ENNReal.toReal_ofReal]
      exact mul_nonneg pi_pos.le (integral_nonneg fun _ => norm_nonneg _)
    obtain ⟨r,hr,hgood⟩ := exists_goodAt (logScaleMeasure A) (B := B) (a := log ν)
      (b := η*log A.card-log ν) (by linarith) (by linarith) (by
        rw [hμ]
        nlinarith [mul_le_mul_of_nonneg_left hsmall pi_pos.le,
          mul_lt_mul_of_pos_right hBK hlnN,
          mul_lt_mul_of_pos_left hlen (show 0 < B by linarith)])
    have ht : (ν:ℝ) ≤ exp r := (log_le_iff_le_exp hv).mp hr.1
    obtain ⟨P,hP,herr⟩ := h A (exp r) hA ht (by
      intro x y hx hxt hty _
      have hxpos : 0 < x := (div_pos (exp_pos _) hv).trans_le hx
      have hypos := (exp_pos _).trans hty
      rw [← logScaleMeasure_interval A hxpos hypos]
      apply interval_bound hgood
      · rwa [log_lt_iff_lt_exp hxpos]
      · rwa [lt_log_iff_exp_lt hypos])
    refine ⟨P, ⟨hP.1.trans (le_max_right _ _),hP.2⟩, herr.trans ?_⟩
    rw [← exp_log hv, ← exp_add, rpow_def_of_pos hN, exp_le_exp]
    linarith [hr.2]
  · obtain ⟨P, hlen, hterms, hval⟩ := singleton_decomposition A
    refine ⟨P, ⟨by omega, fun p hp => ?_⟩, ?_⟩
    · rw [hterms p hp]; exact Finset.card_pos.mpr hA
    · simp [errorEnergy, hval, Real.rpow_nonneg hN.le]

theorem inverseLittlewood_of_reconstruction (h : OneScaleReconstruction) : InverseLittleO :=
  inverseLittleO_of_powerInverse (powerInverse_of_reconstruction h)

theorem strongLittlewood_of_reconstruction (h : OneScaleReconstruction)
    (hP : ProgressionLower) : StrongAsymptotic :=
  strong_of_powerInverse_and_progressionLower (powerInverse_of_reconstruction h) hP

end Littlewood
