module

public import Littlewood.ClusterScales
public import Littlewood.DyadicAveraging

@[expose] public section

/-! Integrating the local lower bound over all scales. The factor log 2
is recovered exactly from the multiplicative change of variables. -/
noncomputable section
open MeasureTheory Real Set
open scoped BigOperators
namespace Littlewood

set_option maxHeartbeats 1400000 in
theorem integrate_scale_profile (F : ℝ → ℝ) (hF : Continuous F) (hFn : ∀ x,0 ≤ F x)
    (H : Finset ℤ) {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (g : ℝ → ℝ) (gi : IntegrableOn g (Ioc a b))
    (point : ∀ y ∈ Ioc a b, g y ≤
      (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y)) :
    (∫ y in Ioc a b,g y) ≤ 2*π*(∫ x in (0:ℝ)..2*b,F x)+K*(4*((clusterScales H).card:ℝ)) := by
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let m := volume.restrict (Ioc a b)
  let ν := volume.restrict (Ioc (1:ℝ) 2)
  let G (p : ℝ × ℝ) := F (p.2*p.1)
  have hG : Continuous G := hF.comp (continuous_snd.mul continuous_fst)
  have hI : Integrable G (m.prod ν) := by
    dsimp only [m,ν]; rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let M := ∫ x in (0:ℝ)..2*b,F x
  have inner (s : ℝ) (hs : s ∈ Ioc (1:ℝ) 2) : (∫ y,F (s*y) ∂m) ≤ s⁻¹*M := by
    have hp := zero_lt_one.trans hs.1
    rw [show (∫ y,F (s*y) ∂m)=∫ y in a..b,F (s*y) by rw [intervalIntegral.integral_of_le hab],
      intervalIntegral.integral_comp_mul_left F hp.ne',smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
    exact intervalIntegral.integral_mono_interval (mul_nonneg hp.le ha.le) (mul_le_mul_of_nonneg_left hab hp.le)
      (mul_le_mul_of_nonneg_right hs.2 (ha.le.trans hab)) (Filter.Eventually.of_forall hFn) (hF.intervalIntegrable ..)
  have invI {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : IntervalIntegrable (fun s : ℝ => s⁻¹) volume u v :=
    (continuousOn_id.inv₀ (fun s hs => (hu.trans_le ((uIcc_of_le huv ▸ hs : s ∈ Icc u v).1)).ne')).intervalIntegrable
  have h_inv := invI zero_lt_one h12
  have sI : Integrable (fun s : ℝ => s⁻¹*M) ν := (h_inv.1.mul_const M)
  have bound := setIntegral_mono_on (μ := volume) (s := Ioc (1:ℝ) 2) (f := fun s => ∫ y,F (s*y) ∂m)
    (g := fun s => s⁻¹*M) hI.integral_prod_right sI measurableSet_Ioc inner
  have swap := integral_integral_swap (f := fun y s => F (s*y)) hI
  change (∫ y,∫ s,F (s*y) ∂ν ∂m)=(∫ s,∫ y,F (s*y) ∂m ∂ν) at swap
  change (∫ s,∫ y,F (s*y) ∂m ∂ν) ≤ ∫ s in Ioc (1:ℝ) 2,s⁻¹*M at bound
  rw [← swap,← intervalIntegral.integral_of_le h12,intervalIntegral.integral_mul_const,
    integral_inv (by norm_num : (0:ℝ) ∉ Set.uIcc 1 2),div_one] at bound
  have sub (y : ℝ) (hy : y ∈ Ioc a b) : y ∈ Ioi (0:ℝ) := ha.trans hy.1
  have errI : Integrable (fun y => clusterError (clusterScales H) y/y) m := by
    have hi (d : ℝ) (hd : d ∈ clusterScales H) : IntegrableOn (separationPenalty d) (Ioi (0:ℝ)) :=
      Integrable.of_integral_ne_zero ((separation_penalty_integral (clusterScales_pos H hd)).trans_ne (by norm_num))
    have whole := integrable_finsetSum (clusterScales H) hi
    have rest : IntegrableOn (fun y => ∑ d ∈ clusterScales H,separationPenalty d y) (Ioc a b) volume :=
      IntegrableOn.mono_set whole sub
    simpa only [clusterError,Finset.sum_div,separationPenalty,m,IntegrableOn] using rest
  have err := clusterError_integral H (Ioc a b) sub
  have integ := setIntegral_mono_on (μ := volume) (s := Ioc a b) gi
    ((hI.integral_prod_left.const_mul (2*π/log 2)).add (errI.const_mul K)) measurableSet_Ioc
    (fun y hy => by simpa only [intervalIntegral.integral_of_le h12,m,ν,G,Pi.add_apply] using point y hy)
  change (∫ y,g y ∂m) ≤ ∫ y, (2*π/log 2)*(∫ s,F (s*y) ∂ν)+K*(clusterError (clusterScales H) y/y) ∂m at integ
  rw [integral_add (hI.integral_prod_left.const_mul _) (errI.const_mul _),integral_const_mul,integral_const_mul] at integ
  apply integ.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left err hK)
  exact (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*π/log 2)).trans_eq
    (by field_simp; ring)


private theorem scale_inv_I {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : ℝ) :
    IntegrableOn (fun y => v/y) (Ioc a b) := by
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume a b :=
    (continuousOn_id.inv₀ (fun s hs => (ha.trans_le ((uIcc_of_le hab ▸ hs : s ∈ Icc a b).1)).ne')).intervalIntegrable
  simpa only [div_eq_mul_inv,IntegrableOn] using hi.1.const_mul v

private theorem scale_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : ℝ) :
    (∫ y in Ioc a b,v/y)=v*log (b/a) := by
  simp only [div_eq_mul_inv v]; rw [integral_const_mul,← intervalIntegral.integral_of_le hab,integral_inv]
  rw [uIcc_of_le hab]; exact fun h => (not_le_of_gt ha) h.1

set_option maxHeartbeats 1400000 in
theorem integrate_interval_scales (F : ℝ → ℝ) (hF : Continuous F) (hFn : ∀ x,0 ≤ F x)
    (H : Finset ℤ) {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (point : ∀ y ∈ Ioc a b, (4/π)/y ≤
      (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y)) :
    (4/π)*log (b/a) ≤ 2*π*(∫ x in (0:ℝ)..2*b,F x)+K*(4*((clusterScales H).card:ℝ)) := by
  rw [← scale_inv_eq ha hab]
  exact integrate_scale_profile F hF hFn H ha hab hK _ (scale_inv_I ha hab _) point

/-- The leading term is integrated over the full window. The bonus is
integrated on its upper subinterval, with one Fourier mass on the right. -/
theorem integrate_two_scale_levels (F : ℝ → ℝ) (hF : Continuous F) (hFn : ∀ x,0 ≤ F x)
    (H : Finset ℤ) {a m b K d : ℝ} (ha : 0<a) (ham : a ≤ m) (hmb : m ≤ b) (hK : 0 ≤ K)
    (base : ∀ y ∈ Ioc a b,(4/π)/y ≤ (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y))
    (bonus : ∀ y ∈ Ioc m b,(4/π+d)/y ≤ (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y)) :
    (4/π)*log (b/a)+d*log (b/m) ≤ 2*π*(∫ x in (0:ℝ)..2*b,F x)+K*(4*((clusterScales H).card:ℝ)) := by
  let W := Ioc a b
  let V := Ioc m b
  have hab := ham.trans hmb
  have sub : V ⊆ W := Ioc_subset_Ioc ham le_rfl
  let f (y : ℝ) := (4/π)/y
  let h (y : ℝ) := V.indicator (fun s => d/s) y
  have fi : IntegrableOn f W := scale_inv_I ha hab _
  have hi : IntegrableOn h W := (scale_inv_I ha hab d).indicator measurableSet_Ioc
  have result := integrate_scale_profile F hF hFn H ha hab hK (fun y => f y+h y) (fi.add hi) (by
    intro y hy; by_cases e : y ∈ V
    · simpa only [f,h,Set.indicator_of_mem e,add_div] using bonus y e
    · simpa only [f,h,Set.indicator_of_notMem e,add_zero] using base y hy)
  change (∫ y in W,f y+h y) ≤ _ at result
  rw [integral_add fi hi] at result
  have eq : (∫ y in W,h y)=d*log (b/m) := by
    dsimp only [h]; rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub]
    exact scale_inv_eq (ha.trans_le ham) hmb d
  rwa [eq,show (∫ y in W,f y)=(4/π)*log (b/a) from scale_inv_eq ha hab _] at result

end Littlewood
