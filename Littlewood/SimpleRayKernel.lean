module

public import Littlewood.InverseLayerCutoff
public import Littlewood.SimpleRayEnergy

@[expose] public section

/-! The convex kernel obtained by integrating the logarithmic layers over
t > 1, and the complementary integral below one. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Littlewood.Diagrams.SimpleRay
open InverseLayer

def highKernel (a : ℝ) := 2*a*arctan a-log (1+a^2)
def lowKernel (a : ℝ) := π*a-highKernel a

theorem high_cont : Continuous highKernel := by unfold highKernel; fun_prop (disch := intros; positivity)
theorem low_cont : Continuous lowKernel := (continuous_const.mul continuous_id).sub high_cont

theorem high_deriv (a : ℝ) : HasDerivAt highKernel (2*arctan a) a := by
  have h := (((hasDerivAt_id a).const_mul 2).mul (hasDerivAt_arctan a)).sub
    ((((hasDerivAt_id a).pow 2).const_add 1).log (by dsimp; positivity))
  convert! h using 1; dsimp [highKernel]; field_simp; ring

theorem high_tangent (s a : ℝ) : highKernel s+2*arctan s*(a-s) ≤ highKernel a := by
  let F (x : ℝ) := highKernel x-2*arctan s*x
  have d (x : ℝ) : HasDerivAt F (2*arctan x-2*arctan s) x := by
    simpa only [F,Pi.sub_def,id_eq,mul_one] using (high_deriv x).sub ((hasDerivAt_id x).const_mul (2*arctan s))
  have low : AntitoneOn F (Iic s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 2*arctan x-2*arctan s) (convex_Iic ..)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
    intro x hx; have l : x ≤ s := interior_subset hx
    linarith only [arctan_le_arctan_iff.mpr l]
  have high : MonotoneOn F (Ici s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 2*arctan x-2*arctan s) (convex_Ici ..)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
    intro x hx; have l : s ≤ x := interior_subset hx
    linarith only [arctan_le_arctan_iff.mpr l]
  have h : F s ≤ F a := by
    rcases le_total a s with h|h
    · exact low h le_rfl h
    · exact high le_rfl h h
  dsimp only [F] at h; linarith only [h]

theorem high_integral {a : ℝ} (an : 0 ≤ a) : (∫ t in Ioi (1:ℝ),kernel a t)=highKernel a := by
  let F (t : ℝ) := t*kernel a t-2*a*arctan (a/t)
  have d (t : ℝ) (ht : t ∈ Ici (1:ℝ)) : HasDerivAt F (kernel a t) t := by
    have tp : 0 < t := zero_lt_one.trans_le ht
    have da := (hasDerivAt_const t a).div (hasDerivAt_id t) tp.ne'
    have dl := ((da.pow 2).const_add 1).log (by dsimp; positivity)
    have f := ((hasDerivAt_id t).mul dl).sub (((hasDerivAt_arctan _).comp t da).const_mul (2*a))
    convert! f using 1; dsimp [F,kernel]; field_simp; ring
  have lim1 : Tendsto (fun t : ℝ => t*kernel a t) atTop (𝓝 0) := by
    have upper : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.const_mul (a^2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t tp using mul_nonneg tp.le (kernel_nonneg ..)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t tp
      have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+(a/t)^2)
      calc
        _ ≤ t*(a/t)^2 := mul_le_mul_of_nonneg_left (by dsimp [kernel]; linarith only [h]) tp.le
        _ = _ := by field_simp
  have rat : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul a
  have lim : Tendsto F atTop (𝓝 0) := by simpa only [F,Function.comp_def,arctan_zero,mul_zero,sub_zero] using lim1.sub ((continuous_arctan.tendsto _ |>.comp rat).const_mul (2*a))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d ((integrable_kernel _ an).mono_set (Ioi_subset_Ioi zero_le_one)) lim]
  simp [F,kernel,highKernel]

theorem low_integral {a : ℝ} (an : 0 ≤ a) : (∫ t in Ioc (0:ℝ) 1,kernel a t)=lowKernel a := by
  have i := integrable_kernel _ an
  have e := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)) (i.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one,integral_kernel _ an,high_integral an] at e
  unfold lowKernel; linarith only [e]

theorem low_nonneg {a : ℝ} (an : 0 ≤ a) : 0 ≤ lowKernel a := by rw [← low_integral an]; exact integral_nonneg fun _ => kernel_nonneg ..

theorem pole_low_integrable {b : ℝ} (bn : 0 ≤ b) : IntegrableOn (poleLayer b) (Ioc 0 1) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable (fun t => 2*(log (1+b)-log t)) μ :=
    ((integrable_const _).sub (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1).const_mul _
  have gm : Measurable (poleLayer b) := measurable_const.mul (continuous_arsinh.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))
  apply hi.mono' gm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  have tp := ht.1
  let x := b/(2*t)
  have xn : 0 ≤ x := div_nonneg bn (by positivity)
  have top : √(1+x^2) ≤ 1+x := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have nonneg : 0 ≤ poleLayer b t := mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr xn)
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg,poleLayer,← log_div (by positivity) tp.ne']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [arsinh]; apply log_le_log (add_pos_of_nonneg_of_pos xn (sqrt_pos.mpr (by positivity)))
  change x+√(1+x^2) ≤ (1+b)/t
  apply (add_le_add_right top x).trans; dsimp only [x]
  field_simp; linarith only [ht.2]

set_option maxHeartbeats 800000 in
/-- Integrating the pole's low scales over the horizontal torus gives the
same cost that occurs in the inverse-layer estimate. -/
theorem mean_low_pole {b : ℝ} (bn : 0 ≤ b) :
    let f (z : Torus) := lowKernel (b/chord z)
    Integrable f torusHaar ∧ (∫ z,f z ∂torusHaar)=poleCost b := by
  intro f
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let K (y : Torus×ℝ) := kernel (b/chord y.1) y.2
  have cm : Measurable chord := (continuous_const.sub (fourier 1).continuous).norm.measurable
  have km : Measurable K := (measurable_const.add (((measurable_const.div (cm.comp measurable_fst)).div measurable_snd).pow_const 2)).log
  have fibres (t : ℝ) (tp : 0 < t) : Integrable (fun z => K (z,t)) torusHaar ∧
      (∫ z : Torus,K (z,t) ∂torusHaar)=poleLayer b t := by
    have h := pole_layer (b:ℂ) tp
    simpa only [K,chord,pole,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bn] using h
  have whole : Integrable K (torusHaar.prod μ) := by
    apply (integrable_prod_iff' km.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (fibres t ht.1).1),?_⟩
    refine (pole_low_integrable bn).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    have nn (z : Torus) : 0 ≤ K (z,t) := kernel_nonneg ..
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]; exact (fibres t ht.1).2.symm
  have low (z : Torus) : (∫ t,K (z,t) ∂μ)=f z := low_integral (a := b/chord z) (div_nonneg bn (norm_nonneg (1-fourier 1 z)))
  refine ⟨whole.integral_prod_left.congr (.of_forall low),?_⟩
  rw [← integral_congr_ae (.of_forall low),integral_integral_swap (f := fun z t => K (z,t)) whole,poleCost]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (fibres t ht.1).2)

end Littlewood.Diagrams.SimpleRay
