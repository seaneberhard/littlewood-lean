module

public import Littlewood.ScaleFloor
public import Littlewood.FourierApprox

@[expose] public section

/-! The localized Littlewood inequality, Proposition 2.8. A finite test set
T witnesses the energy lower bound. The prefix error tests all finite subsets
of the half-line; this avoids any summability convention for an infinite sum. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace Littlewood

def PrefixFit (f : Torus → ℂ) (b : ℤ → ℤ) (m : ℤ) (α : ℝ) : Prop :=
  ∀ X : Finset ℤ, (∀ i ∈ X, i ≤ m) → (∑ i ∈ X, ‖fourierCoeff f i-(b i:ℂ)‖^2) ≤ α

private theorem local_scale_floor_measurable {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hm : Measurable f)
    (b : ℤ → ℤ) (m : ℤ) (T : Finset ℤ) {α s : ℝ} (hfit : PrefixFit f b m α)
    (hs : 64*(1+α) ≤ s) (hE : s ≤ prefixEnergy T b m) :
    1/64 ≤ scaleMass torusHaar f s := by
  have hα : 0 ≤ α := by simpa using hfit ∅ (by simp)
  have hs₀ : 0 < s := by linarith
  by_contra hn
  have hlt : scaleMass torusHaar f s < 1/64 := lt_of_not_ge hn
  obtain ⟨S,hTS,hnear⟩ := partial_sum_approx hf T (sub_pos.mpr hlt)
  let g := trigPoly S (fourierCoeff f)
  have hpre := polynomial_scale_floor S (fourierCoeff f) b m hα hs
    (hE.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hTS) (fun i _ _ => sq_nonneg _)))
    (hfit _ (fun i hi => (Finset.mem_filter.mp hi).2))
  have hupper := scaleMass_upper_l1 hs₀ hf (cm_l2 g) hm g.continuous.measurable
  change 1/64 ≤ scaleMass torusHaar g s at hpre
  change (∫ x, ‖g x-f x‖ ∂torusHaar) < _ at hnear
  linarith

theorem local_scale_floor {f : Torus → ℂ} (hf : MemLp f 2 torusHaar)
    (b : ℤ → ℤ) (m : ℤ) (T : Finset ℤ) {α s : ℝ} (hfit : PrefixFit f b m α)
    (hs : 64*(1+α) ≤ s) (hE : s ≤ prefixEnergy T b m) : 1/64 ≤ scaleMass torusHaar f s := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[torusHaar] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq he
  have hfit' : PrefixFit g b m α := by simpa only [PrefixFit,funext (coeff_ae he)] using hfit
  have h := local_scale_floor_measurable hg hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable b m T hfit' hs hE
  exact h.trans_eq (congrArg (s*·) (integral_congr_ae (he.symm.mono fun _ e => by simp only [e])))

private theorem integrated_floor (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hm : Measurable f)
    {a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (h : ∀ s ∈ Icc a z, 1/64 ≤ scaleMass torusHaar f s) :
    (1/64)*log (z/a) ≤ π*(∫ x, ‖f x‖ ∂torusHaar) := by
  have hz := ha.trans_le haz
  let d (s : ℝ) := ∫ x, kernel ‖f x‖ s ∂torusHaar
  have hi : IntegrableOn d (Ioi (0:ℝ)) :=
    (integrable_kernel_prod (μ := torusHaar) f hm (hf.integrable (by norm_num))).integral_prod_right
  have hsub : Icc a z ⊆ Ioi (0:ℝ) := fun _ hs => ha.trans_le hs.1
  have hl : IntegrableOn (fun s : ℝ => (1/64)*s⁻¹) (Icc a z) :=
    ((continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne')) :
      ContinuousOn (fun s : ℝ => (1/64)*s⁻¹) (Icc a z)).integrableOn_Icc
  have hlocal := setIntegral_mono_on hl (hi.mono_set hsub) measurableSet_Icc (fun s hs => by
    rw [← div_eq_mul_inv,div_le_iff₀ (ha.trans_le hs.1),mul_comm]
    exact h s hs)
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le haz,
    integral_inv (by rw [uIcc_of_le haz]; intro hx; linarith [hx.1])] at hlocal
  apply (hlocal.trans (setIntegral_mono_set hi (Filter.Eventually.of_forall fun s => integral_nonneg (fun _ => kernel_nonneg _ _))
    (Filter.Eventually.of_forall hsub))).trans_eq
  rw [← integral_scaleMass f hm (hf.integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  symm; exact mul_div_cancel_left₀ _ (ne_of_gt hs)

theorem local_littlewood_lower {f : Torus → ℂ} (hf : MemLp f 2 torusHaar)
    (b : ℤ → ℤ) (m : ℤ) (T : Finset ℤ) {α : ℝ} (hfit : PrefixFit f b m α)
    (hE : 64*(1+α) ≤ prefixEnergy T b m) :
    (1/(64*π))*log (prefixEnergy T b m/(64*(1+α))) ≤ ∫ x, ‖f x‖ ∂torusHaar := by
  have hα : 0 ≤ α := by simpa using hfit ∅ (by simp)
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[torusHaar] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq he
  have hfit' : PrefixFit g b m α := by simpa only [PrefixFit,funext (coeff_ae he)] using hfit
  have hh := integrated_floor g hg hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (by positivity) hE
    (fun s hs => local_scale_floor hg b m T hfit' hs.1 hs.2)
  rw [show (∫ x, ‖g x‖ ∂torusHaar) = ∫ x, ‖f x‖ ∂torusHaar from integral_congr_ae (he.symm.mono fun _ e => by simp only [e])] at hh
  calc
    _ = ((1/64)*log (prefixEnergy T b m/(64*(1+α))))/π := by ring
    _ ≤ _ := (div_le_iff₀ pi_pos).mpr (by linarith only [hh])

end Littlewood
