module

public import Littlewood.Truncation

@[expose] public section

/-! Torus norm and support estimates for the function in Lemma 3.3. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

private theorem kernel_integrable_band (a : ℝ) (ha : 0 ≤ a) {c r : ℝ} (hc : 0 < c) :
    IntegrableOn (kernel a) (Icc c r) :=
  (integrable_kernel a ha).mono_set fun _ hx => hc.trans_le hx.1

private theorem clipped_layer {a c r : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcr : c ≤ r) :
    log 2 * (min a r-c) ≤ ∫ s in Icc c r, kernel a s := by
  let v := min a r
  have hcv : c ≤ v := le_min hca hcr
  have hv : v ≤ r := min_le_right _ _
  have hk := kernel_integrable_band a (hc.le.trans hca) (r := r) hc
  have hsmall := setIntegral_ge_of_const_le_real (μ := (volume : Measure ℝ)) (s := Icc c v)
    measurableSet_Icc measure_Icc_lt_top.ne (c := log 2) (f := kernel a) (by
      intro s hs
      have hl : 1 ≤ a/s := (one_le_div (hc.trans_le hs.1)).mpr (hs.2.trans (min_le_left _ _))
      exact log_le_log (by norm_num) (by nlinarith [sq_nonneg (a/s-1)] : 2 ≤ 1+(a/s)^2))
    (kernel_integrable_band a (hc.le.trans hca) hc)
  rw [Real.volume_real_Icc_of_le hcv] at hsmall
  exact hsmall.trans (setIntegral_mono_set hk (Filter.Eventually.of_forall (kernel_nonneg a))
    (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl hv)))

private theorem band_prod (A : Finset ℤ) {c r : ℝ} (hc : 0 < c) :
    Integrable (fun p : Torus × ℝ => kernel ‖positiveSum A p.1‖ p.2)
      (torusHaar.prod (volume.restrict (Icc c r))) := by
  have h := integrable_kernel_prod (μ := torusHaar) (⇑(positiveSum A)) (positiveSum A).continuous.measurable
    ((positiveSum A).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hh := h.integrableOn (s := (univ : Set Torus) ×ˢ Icc c r)
  have hsub : Icc c r ⊆ Ioi (0:ℝ) := fun _ hx => hc.trans_le hx.1
  simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub] using hh

theorem truncated_norms (A : Finset ℤ) (u : C(Torus,ℂ)) {c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (hbound : ∀ x, ‖u x * positiveSum A x‖ ≤ min ‖positiveSum A x‖ r) :
    (log 2)*(∫ x, ‖truncatedSum A u c x‖ ∂torusHaar) ≤
      c*density A c + ∫ s in Icc c r, density A s ∧
    (∫ x, ‖truncatedSum A u c x‖^2 ∂torusHaar) ≤ r*∫ x, ‖truncatedSum A u c x‖ ∂torusHaar := by
  let E := levelSet A c
  let Y := truncatedSum A u c
  let J := Icc c r
  let g := positiveSum A
  have hY := truncatedSum_memLp A u c
  have hiY := (hY.integrable (by norm_num)).norm
  have hm := levelSet_measurable A c
  have hprod := band_prod A (r := r) hc
  have layer (x : Torus) : log 2*‖Y x‖ ≤ E.indicator (fun _ => log 2*c) x +
      ∫ s in J, kernel ‖g x‖ s := by
    by_cases hx : x ∈ E
    · have hz : c ≤ ‖g x‖ := hx
      rw [indicator_of_mem hx]
      have hnorm : ‖Y x‖ ≤ min ‖g x‖ r := by simpa [Y,truncatedSum,show x ∈ levelSet A c from hx] using hbound x
      linarith only [clipped_layer hc hz hcr, mul_le_mul_of_nonneg_left hnorm (log_pos (by norm_num : (1:ℝ)<2)).le]
    · simp [Y,truncatedSum,show x ∉ levelSet A c from hx,hx]
      exact integral_nonneg fun s => kernel_nonneg _ _
  have hpoint (x : Torus) : ‖Y x‖ ≤ r := by
    by_cases hx : x ∈ E
    · exact (by simpa [Y,truncatedSum,show x ∈ levelSet A c from hx] using hbound x : ‖Y x‖ ≤ min ‖g x‖ r).trans (min_le_right ..)
    · simpa [Y,truncatedSum,show x ∉ levelSet A c from hx] using hc.le.trans hcr
  constructor
  · have hI := (integrable_const (μ := torusHaar) (log 2*c)).indicator hm
    have hL := integral_mono (hiY.const_mul (log 2)) (hI.add hprod.integral_prod_left) layer
    change (∫ x, log 2*‖Y x‖ ∂torusHaar) ≤ ∫ x, E.indicator _ x + (∫ s in J, kernel ‖g x‖ s) ∂torusHaar at hL
    rw [integral_const_mul,integral_add hI hprod.integral_prod_left,integral_indicator_const _ hm,
      smul_eq_mul] at hL
    have hswap := integral_integral_swap (f := fun x s => kernel ‖g x‖ s) hprod
    change (∫ x, ∫ s in J, kernel ‖g x‖ s ∂volume ∂torusHaar) = ∫ s in J, ∫ x, kernel ‖g x‖ s ∂torusHaar at hswap
    simp only [g,density_circle] at hswap
    rw [show (∫ x, ∫ s in J, kernel ‖g x‖ s ∂volume ∂torusHaar) = _ from hswap] at hL
    have hmass := (le_div_iff₀ (mul_pos hc (log_pos (by norm_num : (1:ℝ)<2)))).mp (levelSet_bound A hc)
    change torusHaar.real E * _ ≤ _ at hmass
    linarith only [hL,hmass]
  · calc
      _ ≤ ∫ x, r*‖Y x‖ ∂torusHaar := by
        apply integral_mono (hY.integrable_norm_pow (p := 2) (by decide)) (hiY.const_mul _)
        intro x; change ‖Y x‖^2 ≤ _; rw [sq]; exact mul_le_mul_of_nonneg_right (hpoint x) (norm_nonneg _)
      _ = _ := integral_const_mul _ _

end Littlewood
