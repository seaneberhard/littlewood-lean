module

public import Littlewood.SimpleRayKernel
public import Littlewood.EqualChordInterval

@[expose] public section

/-! The scalar pole costs appearing in the two weighted tail comparisons. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace Littlewood.Diagrams.SimpleRay
open InverseLayer

theorem chord_le_two (v : Torus) : chord v ≤ 2 := by
  simpa only [chord,norm_one,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier 1 v)

theorem low_mono {a b : ℝ} (an : 0 ≤ a) (ab : a ≤ b) : lowKernel a ≤ lowKernel b := by
  rw [← low_integral an,← low_integral (an.trans ab)]
  apply integral_mono ((integrable_kernel _ an).mono_set Ioc_subset_Ioi_self) ((integrable_kernel _ (an.trans ab)).mono_set Ioc_subset_Ioi_self)
  intro t; apply log_le_log (by positivity : 0 < 1+(a/t)^2)
  rw [div_pow,div_pow]; exact add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ an ab 2) (sq_nonneg _)) _

theorem joint_low_integrable :
    Integrable (fun p : Torus×Torus => lowKernel (chord p.2/chord p.1)) (torusHaar.prod torusHaar) := by
  have c : Continuous chord := (continuous_const.sub (fourier 1).continuous).norm
  have m := low_cont.measurable.comp ((c.measurable.comp measurable_snd).div (c.measurable.comp measurable_fst))
  apply ((mean_low_pole (by norm_num : (0:ℝ)≤2)).1.comp_fst torusHaar).mono' m.aestronglyMeasurable
  apply ae_of_all; intro p
  change |lowKernel (chord p.2/chord p.1)| ≤ lowKernel (2/chord p.1)
  have nn : 0 ≤ chord p.2/chord p.1 := div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [abs_of_nonneg (low_nonneg nn)]; exact low_mono nn (div_le_div_of_nonneg_right (chord_le_two _) (norm_nonneg _))

theorem cost_profile :
    Integrable (fun v => poleCost (chord v)) torusHaar ∧
      (∫ v,poleCost (chord v) ∂torusHaar)=∫ t in Ioc (0:ℝ) 1,intervalLayer t ∧
      IntegrableOn intervalLayer (Ioc 0 1) := by
  let P (p : Torus×ℝ) := poleLayer (chord p.1) p.2
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have c : Continuous chord := (continuous_const.sub (fourier 1).continuous).norm
  have m : Measurable P := measurable_const.mul (continuous_arsinh.measurable.comp
    ((c.measurable.comp measurable_fst).div (measurable_const.mul measurable_snd)))
  have whole : Integrable P (torusHaar.prod μ) := by
    apply ((pole_low_integrable (by norm_num : (0:ℝ)≤2)).comp_snd torusHaar).mono' m.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := torusHaar)).ae (ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc)] with p ht
    change |2*arsinh (chord p.1/(2*p.2))| ≤ 2*arsinh (2/(2*p.2))
    have positive : 0 ≤ 2*p.2 := mul_nonneg (by norm_num) ht.1.le
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (arsinh_nonneg_iff.mpr (div_nonneg (show 0 ≤ chord p.1 from norm_nonneg _) positive)))]
    exact mul_le_mul_of_nonneg_left (arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right (chord_le_two _) positive)) (by norm_num)
  have e : (fun t => ∫ v,P (v,t) ∂torusHaar)=ᵐ[μ] intervalLayer := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    rw [(intervalLayer_formula ht.1).2]
    exact integral_congr_ae (.of_forall fun v => by dsimp only [P,poleLayer,chord]; congr 2; ring)
  exact ⟨whole.integral_prod_left,(integral_integral_swap (f := fun v t => P (v,t)) whole).trans (integral_congr_ae e),
    whole.integral_prod_right.congr e⟩

private theorem cubic_lower {x : ℝ} (xn : 0 ≤ x) : x-x^3/6 ≤ arsinh x := by
  let F (y : ℝ) := arsinh y-y+y^3/6
  have d (y : ℝ) : HasDerivAt F ((√(1+y^2))⁻¹-1+y^2/2) y := by
    convert! ((hasDerivAt_arsinh y).sub (hasDerivAt_id y)).add (((hasDerivAt_id y).pow 3).div_const 6) using 1; dsimp; ring
  have mono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => (√(1+y^2))⁻¹-1+y^2/2) (convex_Ici ..)
      (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => (d y).hasDerivWithinAt)
    intro y _
    let s := √(1+y^2)
    have sp : 0<s := sqrt_pos.mpr (by positivity)
    have sq : s^2=1+y^2 := sq_sqrt (by positivity)
    change 0 ≤ s⁻¹-1+y^2/2
    have id : (y^2/2-1)*s+1=(s-1)^2*(s+2)/2 := by linear_combination -(s/2)*sq
    have pos : 0 ≤ (s-1)^2*(s+2)/2 := by positivity
    have h : 0 ≤ (s⁻¹-1+y^2/2)*s := by rw [show (s⁻¹-1+y^2/2)*s=(y^2/2-1)*s+1 by field_simp; ring]; linarith only [id,pos]
    exact nonneg_of_mul_nonneg_left h sp
  have h := mono (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) xn xn
  dsimp only [F] at h; norm_num at h; linarith only [h]

private def reciprocalLower (t : ℝ) := 4/π*(t-t^3/9)

private theorem reciprocal_bound {t : ℝ} (ht : 0 < t) : reciprocalLower t ≤ intervalLayer t⁻¹ := by
  rw [(intervalLayer_formula (inv_pos.mpr ht)).2]
  let x (v : Torus) := t*(chord v/2)
  have c : Continuous x := continuous_const.mul ((continuous_const.sub (fourier 1).continuous).norm.div_const 2)
  have e (v : Torus) : ‖1-fourier 1 v‖/t⁻¹/2=x v := by dsimp [x,chord]; rw [div_inv_eq_mul]; ring
  simp_rw [e]
  have ci {g : Torus → ℝ} (c : Continuous g) := c.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have cmp := integral_mono (ci (continuous_const.mul (c.sub ((c.pow 3).div_const 6)))) (ci (continuous_const.mul (continuous_arsinh.comp c)))
    (fun v => mul_le_mul_of_nonneg_left (cubic_lower (x := x v) (mul_nonneg ht.le (div_nonneg (norm_nonneg _) (by norm_num)))) (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans _ cmp
  change _ ≤ ∫ v : Torus,(fun b => 2*(t*(b/2)-(t*(b/2))^3/6)) ‖1-fourier 1 v‖ ∂torusHaar
  rw [chord_distribution (fun b => 2*(t*(b/2)-(t*(b/2))^3/6)),le_div_iff₀ pi_pos]
  have form (v : ℝ) : 2*(t*(2*sin v/2)-(t*(2*sin v/2))^3/6)=(2*t)*sin v+(-(t^3/3))*sin v^3 := by ring
  simp_rw [form]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_sin,cos_pi,cos_zero]
  norm_num [reciprocalLower]; field_simp; ring_nf; rfl

theorem mean_cost_lower : (2.6:ℝ) ≤ ∫ v,poleCost (chord v) ∂torusHaar := by
  rw [cost_profile.2.1]
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have c : Continuous reciprocalLower := by unfold reciprocalLower; fun_prop
  have vi : Integrable reciprocalLower μ := (c.intervalIntegrable ..).1
  have li : Integrable log μ := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
  have comp : (∫ t,reciprocalLower t-2*log t ∂μ) ≤ ∫ t,intervalLayer t ∂μ := by
    apply integral_mono_ae (vi.sub (li.const_mul 2)) cost_profile.2.2
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    change reciprocalLower t-2*log t ≤ intervalLayer t
    linarith only [reciprocal_bound ht.1,intervalLayer_reciprocal ht.1]
  rw [integral_sub (f := reciprocalLower) (g := fun t => 2*log t) vi (li.const_mul 2),integral_const_mul] at comp
  have logMean : (∫ t,log t ∂μ)= -1 := by rw [← intervalIntegral.integral_of_le zero_le_one,integral_log]; norm_num
  have poly : (∫ t,reciprocalLower t ∂μ)=17/(9*π) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [reciprocalLower]; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t^3/9) (continuous_id.intervalIntegrable ..)
      (((continuous_id.pow 3).div_const 9).intervalIntegrable ..),intervalIntegral.integral_div,integral_id,integral_pow]; norm_num; ring
  have num : (0.6:ℝ) ≤ 17/(9*π) := (le_div_iff₀ (by positivity)).mpr (by linarith only [pi_lt_d6])
  linarith only [comp,logMean,poly,num]

end Littlewood.Diagrams.SimpleRay
