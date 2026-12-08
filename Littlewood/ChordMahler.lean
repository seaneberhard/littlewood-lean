module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Littlewood.QuadratureSlices
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! The two circle averages of Proposition 2.31(d). -/
noncomputable section
open Real MeasureTheory Filter Metric
open scoped Topology
namespace Littlewood.Diagrams.Quadrature

theorem log_mean_affine_chord {p q : ℝ} (hp : 0<p) (hq : 0 ≤ q) :
    (∫ x : Torus,log (p+q*‖1-fourier 1 x‖^2) ∂torusHaar)=log ((p+2*q+√(p*(p+4*q)))/2) := by
  have n : ‖-(q:ℂ)‖=q := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  have pos : 2*‖-(q:ℂ)‖<p+2*q := by rw [n]; linarith
  have eval (x : Torus) : ‖affineLaurent (p+2*q) (-(q:ℂ)) (fourier 1 x)‖=p+q*‖1-fourier 1 x‖^2 := by
    rw [chord_affine _ _ _ (norm_character ..),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  simp_rw [← eval]; rw [log_affine_mean pos,n]
  dsimp only [largeRoot]; rw [show (p+2*q)^2-4*q^2=p*(p+4*q) by ring]

theorem mean_inv_affine_chord {p q : ℝ} (hp : 0<p) (hq : 0 ≤ q) :
    (∫ x : Torus,(p+q*‖1-fourier 1 x‖^2)⁻¹ ∂torusHaar)=(√(p*(p+4*q)))⁻¹ := by
  let u (x : Torus) := q*‖1-fourier 1 x‖^2
  have cont : Continuous u := continuous_const.mul ((continuous_const.sub (fourier 1).continuous).norm.pow 2)
  have nn (x) : 0 ≤ u x := mul_nonneg hq (sq_nonneg _)
  let F (s : ℝ) (x : Torus) := log (s+u x)
  let V (s : ℝ) (x : Torus) := (s+u x)⁻¹
  have inside (s : ℝ) (hs : s ∈ ball p (p/2)) : p/2<s := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs; linarith only [hs.1]
  have D := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torusHaar) (x₀ := p) (F := F) (F' := V)
    (bound := fun _ => (p/2)⁻¹) (Metric.ball_mem_nhds p (half_pos hp))
    (Eventually.of_forall fun s => (Real.measurable_log.comp (continuous_const.add cont).measurable).aestronglyMeasurable)
    (((continuous_const.add cont).log fun x => (add_pos_of_pos_of_nonneg hp (nn x)).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.add cont).measurable.inv.aestronglyMeasurable)
    (Eventually.of_forall fun x s hs => by
      have h : p/2 ≤ s+u x := by linarith only [inside s hs,nn x]
      dsimp only [V]; rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ((half_pos hp).trans_le h))]
      exact inv_anti₀ (half_pos hp) h)
    (integrable_const _)
    (Eventually.of_forall fun x s hs => by
      have nz : s+u x ≠ 0 := by have := inside s hs; linarith only [this,nn x,hp]
      simpa [F,V,one_div] using ((hasDerivAt_id s).add_const (u x)).log nz)
  let d := √(p*(p+4*q))
  have dp : 0<d := by dsimp [d]; positivity
  have dsq : d^2=p*(p+4*q) := sq_sqrt (by positivity)
  have der : HasDerivAt (fun s : ℝ => log ((s+2*q+√(s*(s+4*q)))/2))
      (((1+(1*(p+4*q)+p*1)/(2*d))/2)/((p+2*q+d)/2)) p := by
    apply HasDerivAt.log _ (by change (p+2*q+d)/2 ≠ 0; positivity)
    apply HasDerivAt.div_const
    exact ((hasDerivAt_id p).add_const (2*q)).add (((hasDerivAt_id p).mul ((hasDerivAt_id p).add_const (4*q))).sqrt (by change p*(p+4*q) ≠ 0; positivity))
  have eq : (fun s => ∫ x,F s x ∂torusHaar) =ᶠ[𝓝 p] fun s => log ((s+2*q+√(s*(s+4*q)))/2) := by
    filter_upwards [lt_mem_nhds hp] with s hs using log_mean_affine_chord hs hq
  have h := (D.2.congr_of_eventuallyEq eq.symm).unique der
  change (∫ x,V p x ∂torusHaar)=d⁻¹
  rw [h]; field_simp [dp.ne',show p+2*q+d ≠ 0 by positivity]; nlinarith only [dsq]

end Littlewood.Diagrams.Quadrature
