module

public import Littlewood.DiagramScaleComparison
public import Littlewood.ChordProduct
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

/-! The interval comparison term in the dyadic tail. An upper bound
on each dyadic window suffices when passing to the limit in (4.8). -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams

def intervalLayer (t : ℝ) := ∫ x,kernel ‖intervalModel x‖ t ∂productHaar Bool

private theorem chord_slice {s : ℝ} (hs : 0 ≤ s) :
    let f (x : Torus) := log (1+(s/‖1-fourier 1 x‖)^2)
    Integrable f torusHaar ∧ (∫ x,f x ∂torusHaar) = 2*arsinh (s/2) := by
  intro f
  rcases hs.eq_or_lt with h|h
  · subst s; simp [f]
  let d (x : Torus) := ‖1-fourier 1 x‖
  have dc : Continuous d := (continuous_const.sub (fourier 1).continuous).norm
  let a (x : Torus) := log (s^2+d x^2)
  have ac : Continuous a := (continuous_const.add (dc.pow 2)).log (fun x => (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg (d x))).ne')
  have ai : Integrable a torusHaar := ac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : f =ᵐ[torusHaar] fun x => a x-2*log (d x) := by
    filter_upwards [nonzero_character_ae] with x hx
    have dp : 0<d x := norm_pos_iff.mpr hx
    dsimp only [f,a]
    change log (1+(s/d x)^2)=_
    rw [show 1+(s/d x)^2=(s^2+d x^2)/(d x)^2 by field_simp; ring,
      log_div (by positivity) (by positivity),log_pow]; norm_num
  obtain ⟨di,dm⟩ := log_chord_integrable_mean
  change Integrable (fun x => log (d x)) torusHaar at di
  change (∫ x,log (d x) ∂torusHaar)=0 at dm
  refine ⟨(ai.sub (di.const_mul 2)).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub ai (di.const_mul 2),integral_const_mul,dm,mul_zero,sub_zero]
  have ch := Quadrature.log_mean_affine_chord (sq_pos_of_pos h) (by norm_num : (0:ℝ) ≤ 1)
  simp only [one_mul,mul_one] at ch
  change (∫ x,log (s^2+‖1-fourier 1 x‖^2) ∂torusHaar) = _
  rw [ch,arsinh]
  have root : √(s^2*(s^2+4)) = s*√(s^2+4) := by rw [sqrt_mul (sq_nonneg _),sqrt_sq h.le]
  have rt : √(1+(s/2)^2)=√(s^2+4)/2 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),div_pow (√(s^2+4)),sq_sqrt (by positivity)]; ring
  rw [root,rt,show (s^2+2+s*√(s^2+4))/2=(s/2+√(s^2+4)/2)^2 by
    nlinarith only [sq_sqrt (show 0 ≤ s^2+4 by positivity)],log_pow]; norm_num

private def coords : UnitAddTorus Bool →+ Torus × Torus where
  toFun x := (x false,x true)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coords_preserving :
    MeasurePreserving coords (productHaar Bool) (torusHaar.prod torusHaar) := by
  apply AddMonoidHom.measurePreserving
  · exact (continuous_apply false).prodMk (continuous_apply true)
  · rintro ⟨a,b⟩; exact ⟨fun i => if i then b else a,rfl⟩
  · simp

theorem intervalLayer_formula {t : ℝ} (ht : 0<t) :
    Integrable (fun x => kernel ‖intervalModel x‖ t) (productHaar Bool) ∧
    intervalLayer t=∫ w : Torus,2*arsinh (‖1-fourier 1 w‖/t/2) ∂torusHaar := by
  let b (w : Torus) := ‖1-fourier 1 w‖/t
  let F (p : Torus × Torus) := log (1+(b p.2/‖1-fourier 1 p.1‖)^2)
  have bc : Continuous b := (continuous_const.sub (fourier 1).continuous).norm.div_const t
  have dm : Measurable (fun x : Torus => ‖1-fourier 1 x‖) := (continuous_const.sub (fourier 1).continuous).norm.measurable
  have fm : Measurable F := (measurable_const.add (((bc.measurable.comp measurable_snd).div (dm.comp measurable_fst)).pow_const 2)).log
  have eq (x) : kernel ‖intervalModel x‖ t=F (coords x) := by
    dsimp only [kernel,intervalModel,F,b,coords,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [norm_div]; congr 2; ring
  have good (w : Torus) := chord_slice (s := b w) (by dsimp [b]; positivity)
  have ii : Integrable F (torusHaar.prod torusHaar) := by
    apply (integrable_prod_iff' fm.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun w => (good w).1),?_⟩
    have pt (w : Torus) : (∫ z : Torus,‖F (z,w)‖ ∂torusHaar)=2*arsinh (b w/2) := by
      have nn (z) : 0 ≤ F (z,w) := log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]; exact (good w).2
    simp_rw [pt]
    have cont : Continuous (fun w => 2*arsinh (b w/2)) := continuous_const.mul (continuous_arsinh.comp (bc.div_const 2))
    exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pull := (coords_preserving.integrable_comp ii.aestronglyMeasurable).mpr ii
  refine ⟨by simpa only [eq,Function.comp_def] using pull,?_⟩
  unfold intervalLayer; simp_rw [eq]; rw [integral_pullback coords_preserving ii.aestronglyMeasurable,integral_prod_symm _ ii]
  apply integral_congr_ae; exact .of_forall fun w => (good w).2

theorem intervalLayer_le {t : ℝ} (ht : 0<t) : intervalLayer t ≤ (4/π)/t := by
  rw [(intervalLayer_formula ht).2]
  let b (w : Torus) := ‖1-fourier 1 w‖/t
  have cm : (∫ w : Torus,b w ∂torusHaar)=(4/π)/t := by
    dsimp only [b]; rw [integral_div]; congr 1
    simpa [sub_eq_add_neg] using chord_mean_frequency 1 (by decide) 1 (-1) (by simp) (by simp)
  rw [← cm]
  have bc : Continuous b := by unfold b; fun_prop
  have cont : Continuous (fun w => 2*arsinh (b w/2)) := continuous_const.mul (continuous_arsinh.comp (bc.div_const 2))
  apply integral_mono (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (bc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro w; have nn : 0 ≤ b w/2 := by dsimp only [b]; positivity
  have cmp : arsinh (b w/2) ≤ b w/2 := sinh_le_sinh.mp ((sinh_arsinh _).le.trans (self_le_sinh_iff.mpr nn))
  linarith only [cmp]

end Littlewood.Diagrams
