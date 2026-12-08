module

public import Littlewood.ClippedDeficit
public import Littlewood.ScaleSeparation

@[expose] public section

/-! An averaged kernel estimate from truncated first moments. -/
noncomputable section
open Set Real MeasureTheory
namespace Littlewood

private def tailWeight (u : ℝ) := u^(-2:ℝ)
private theorem tailWeight_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ tailWeight u := rpow_nonneg hu _
private theorem tailWeight_eq {u : ℝ} (hu : 0 ≤ u) : tailWeight u = (u^2)⁻¹ := by
  simp [tailWeight,Real.rpow_neg hu,Real.rpow_two]
private theorem tailWeight_int : (∫ u in Ioi (1:ℝ),tailWeight u)=1 := by
  rw [show (∫ u in Ioi (1:ℝ),tailWeight u) = _ from integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos]; norm_num
private theorem tailWeight_I : IntegrableOn tailWeight (Ioi (1:ℝ)) := integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos

private theorem tailMultiplier_I {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) :
    IntegrableOn (fun u => min a (T*u)*tailWeight u) (Ioi (1:ℝ)) := by
  refine (tailWeight_I.const_mul a).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  · exact (show Measurable (fun u : ℝ => min a (T*u)*tailWeight u) by unfold tailWeight; fun_prop).aestronglyMeasurable
  · intro u hu; have hp : 0 ≤ u := (zero_lt_one.trans hu).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_min ha (mul_nonneg hT hp)) (tailWeight_nn hp))]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (tailWeight_nn hp)

private theorem tailMultiplier_lower {a T : ℝ} (hT : 0 < T) (ha : T ≤ a) :
    T*log (a/T) ≤ ∫ u in Ioi (1:ℝ), min a (T*u)*tailWeight u := by
  let U := a/T
  have hU : 1 ≤ U := (one_le_div hT).mpr ha
  have hi := tailMultiplier_I (hT.le.trans ha) hT.le
  have sub : Ioc (1:ℝ) U ⊆ Ioi 1 := fun _ h => h.1
  have bd := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi (fun u (hu : 1 < u) =>
    mul_nonneg (le_min (hT.le.trans ha) (mul_nonneg hT.le (zero_le_one.trans hu.le))) (rpow_nonneg (zero_le_one.trans hu.le) _))) (Filter.Eventually.of_forall sub)
  have eq (u : ℝ) (hu : u ∈ Ioc (1:ℝ) U) : min a (T*u)*tailWeight u=T*u⁻¹ := by
    have hup := zero_lt_one.trans hu.1
    rw [min_eq_right (by simpa only [mul_comm T u] using (le_div_iff₀ hT).mp hu.2),tailWeight_eq hup.le]
    field_simp
  change (∫ u in Ioc 1 U,min a (T*u)*tailWeight u) ≤ ∫ u in Ioi 1,min a (T*u)*tailWeight u at bd
  rw [setIntegral_congr_fun measurableSet_Ioc eq,integral_const_mul,← intervalIntegral.integral_of_le hU,
    integral_inv (by rw [uIcc_of_le hU]; intro h; linarith [h.1]),div_one] at bd
  exact bd

private theorem kernel_tail_majorant {a t T : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hT : t ≤ T) :
    (∫ s in Icc t T,kernel a s) ≤ π*min a T+2*(∫ u in Ioi (1:ℝ),min a (T*u)*tailWeight u) := by
  have hp := ht.trans_le hT
  have sub : Icc t T ⊆ Ioi 0 := fun _ hs => ht.trans_le hs.1
  have small (v : ℝ) (hv : 0 ≤ v) : (∫ s in Icc t T,kernel v s) ≤ π*v := by
    exact (setIntegral_mono_set (integrable_kernel v hv) (Filter.Eventually.of_forall (kernel_nonneg v)) (Filter.Eventually.of_forall sub)).trans_eq
      (by simpa [mul_comm] using integral_kernel v hv)
  by_cases h : a ≤ T
  · rw [min_eq_left h]; apply (small a ha).trans; apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun u (hu : 1 < u) =>
      mul_nonneg (le_min ha (mul_nonneg hp.le (zero_le_one.trans hu.le))) (rpow_nonneg (zero_le_one.trans hu.le) _)))
  have hTa := le_of_not_ge h
  have hlog := log_nonneg ((one_le_div hp).mpr hTa)
  have point (s : ℝ) (hs : s ∈ Icc t T) : kernel a s ≤ kernel T s+2*log (a/T) := by
    have hratio : 1 ≤ a/T := (one_le_div hp).mpr hTa
    have h₁ : 1 ≤ (a/T)^2 := by nlinarith only [sq_nonneg (a/T-1),hratio]
    have h' : 1+(a/s)^2 ≤ (1+(T/s)^2)*(a/T)^2 := by
      rw [add_mul,one_mul,← mul_pow,show T/s*(a/T)=a/s by have hs₀ := ht.trans_le hs.1; field_simp]
      linarith only [h₁]
    have row := log_le_log (by positivity : 0 < 1+(a/s)^2) h'
    rw [log_mul (by positivity) (pow_ne_zero _ (div_pos (hp.trans_le hTa) hp).ne'),log_pow] at row
    exact row
  have hrow := setIntegral_mono_on ((integrable_kernel a ha).mono_set sub)
    (((integrable_kernel T hp.le).mono_set sub).add (integrableOn_const measure_Icc_lt_top.ne)) measurableSet_Icc point
  change _ ≤ ∫ s in Icc t T,kernel T s+2*log (a/T) at hrow
  rw [integral_add ((integrable_kernel T hp.le).mono_set sub) (integrableOn_const measure_Icc_lt_top.ne),
    setIntegral_const,Real.volume_real_Icc_of_le hT,smul_eq_mul] at hrow
  rw [min_eq_right hTa]
  have tail := tailMultiplier_lower hp hTa
  linarith only [hrow,small T hp.le,tail,mul_nonneg ht.le hlog]

set_option maxHeartbeats 750000 in
theorem kernel_window_with_excess (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hm : Measurable f)
    {t T S : ℝ} (hS : 0 ≤ S) (ht : 0<t) (hT : t ≤ T)
    (clip : ∀ r, t ≤ r → clippedMass f r ≤ 1+S+log (r/t)) :
    (∫ s in Icc t T, ∫ x,kernel ‖f x‖ s ∂torusHaar) ≤ 14*(1+S+log (T/t)) := by
  let m := volume.restrict (Ioi (1:ℝ))
  let w (q : Torus × ℝ) := min ‖f q.1‖ (T*q.2)*tailWeight q.2
  have hp := ht.trans_le hT
  have hI : Integrable w (torusHaar.prod m) := by
    have major := (hf.integrable (by norm_num)).norm.mul_prod tailWeight_I
    apply major.mono' (((hm.comp measurable_fst).norm.min (measurable_const.mul measurable_snd)).mul (measurable_snd.pow_const _)).aestronglyMeasurable
    have hu : ∀ᵐ q : Torus × ℝ ∂torusHaar.prod m, q.2 ∈ Ioi (1:ℝ) :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    filter_upwards [hu] with q hq
    have h₀ : 0 ≤ q.2 := zero_le_one.trans hq.le
    change ‖min ‖f q.1‖ (T*q.2)*tailWeight q.2‖ ≤ ‖f q.1‖*tailWeight q.2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_min (norm_nonneg _) (mul_nonneg hp.le h₀)) (tailWeight_nn h₀))]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (tailWeight_nn h₀)
  have sub : Icc t T ⊆ Ioi (0:ℝ) := fun _ hs => ht.trans_le hs.1
  have hK := integrable_kernel_prod (μ := torusHaar) f hm (hf.integrable (by norm_num))
  have hpK : Integrable (fun p : Torus × ℝ => kernel ‖f p.1‖ p.2) (torusHaar.prod (volume.restrict (Icc t T))) := by
    have hh := hK.integrableOn (s := (univ:Set Torus) ×ˢ Icc t T)
    simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr sub] using hh
  have swap := integral_integral_swap (f := fun x u => min ‖f x‖ (T*u)*tailWeight u) hI
  have cI : Integrable (fun x => min ‖f x‖ T) torusHaar := by
    apply (hf.integrable (by norm_num)).norm.mono' (hm.norm.min measurable_const).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (norm_nonneg _) hp.le)]; exact min_le_left ..
  have leadingI := cI.const_mul π
  have tailI := hI.integral_prod_left.const_mul (2 : ℝ)
  have point := integral_mono hpK.integral_prod_left (leadingI.fun_add tailI)
    (fun x => kernel_tail_majorant (norm_nonneg (f x)) ht hT)
  rw [← integral_integral_swap (f := fun x s => kernel ‖f x‖ s) hpK]
  change (∫ x,(∫ s in Icc t T,kernel ‖f x‖ s) ∂torusHaar) ≤ ∫ x,π*min ‖f x‖ T+2*(∫ u,min ‖f x‖ (T*u)*tailWeight u ∂m) ∂torusHaar at point
  rw [integral_add (f := fun x => π*min ‖f x‖ T) (g := fun x => 2*(∫ u,min ‖f x‖ (T*u)*tailWeight u ∂m)) leadingI tailI,integral_const_mul,integral_const_mul,swap] at point
  simp_rw [integral_mul_const] at point
  let D := 1+S+log (T/t)
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hS,log_nonneg ((one_le_div ht).mpr hT)]
  have hR := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) one_pos
  have weight (u : ℝ) (hu : u ∈ Ioi (1:ℝ)) :
      clippedMass f (T*u)*tailWeight u ≤ D*tailWeight u+2*u^(-(3/2):ℝ) := by
    have hu₀ : 0 < u := zero_lt_one.trans hu
    have le := clip (T*u) (hT.trans (le_mul_of_one_le_right hp.le hu.le))
    rw [show T*u/t=(T/t)*u by ring,log_mul (div_pos hp ht).ne' hu₀.ne'] at le
    have lu := log_le_rpow_div hu₀.le (by norm_num : (0:ℝ)<1/2)
    have e : (u^(1/2:ℝ)/(1/2))*tailWeight u=2*u^(-(3/2):ℝ) := by
      dsimp only [tailWeight]; rw [show -(3/2:ℝ)=1/2+(-2) by norm_num,Real.rpow_add hu₀]; ring
    rw [← e,← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only [le,lu]) (rpow_nonneg hu₀.le _)
  have rhsI : Integrable (fun u => D*tailWeight u+2*u^(-(3/2):ℝ)) m :=
    (tailWeight_I.const_mul D).fun_add (hR.const_mul 2)
  have wi : Integrable (fun u => clippedMass f (T*u)*tailWeight u) m := by
    have ae := hI.integral_prod_right
    change Integrable (fun u => ∫ x,min ‖f x‖ (T*u)*tailWeight u ∂torusHaar) m at ae
    simpa only [integral_mul_const,clippedMass] using ae
  have bd := setIntegral_mono_on wi rhsI measurableSet_Ioi weight
  change _ ≤ ∫ u in Ioi (1:ℝ),D*tailWeight u+2*u^(-(3/2):ℝ) at bd
  rw [integral_add (f := fun u => D*tailWeight u) (g := fun u => 2*u^(-(3/2):ℝ)) (tailWeight_I.const_mul _) (hR.const_mul _),integral_const_mul,integral_const_mul,tailWeight_int,
    integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) one_pos] at bd
  norm_num at bd
  change _ ≤ π*clippedMass f T+2*(∫ u,clippedMass f (T*u)*tailWeight u ∂m) at point
  apply point.trans; change _ ≤ 14*D
  have p := mul_le_mul_of_nonneg_left (clip T hT) pi_pos.le
  change π*clippedMass f T ≤ π*D at p
  nlinarith only [p,bd,hD,mul_le_mul_of_nonneg_right pi_le_four (zero_le_one.trans hD)]

theorem kernel_window_of_clipped (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hm : Measurable f)
    {t T : ℝ} (ht : 0<t) (hT : t ≤ T)
    (clip : ∀ r, t ≤ r → clippedMass f r ≤ 1+log (r/t)) :
    (∫ s in Icc t T, ∫ x,kernel ‖f x‖ s ∂torusHaar) ≤ 14*(1+log (T/t)) := by
  simpa only [add_zero] using kernel_window_with_excess f hf hm (S := 0) le_rfl ht hT (by simpa only [add_zero] using clip)

end Littlewood
