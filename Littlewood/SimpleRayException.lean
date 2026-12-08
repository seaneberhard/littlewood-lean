module

public import Littlewood.EndpointMean
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The exceptional coefficient 1-w+w² in (4.4).
On the two end intervals of angular length 1/2, sin θ ≤ θ gives
a polynomial minorant. Its integral suffices for strict positivity. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams

theorem chord_distribution (F : ℝ → ℝ) :
    (∫ w : Torus,F ‖1-fourier 1 w‖ ∂torusHaar)=(∫ x in (0:ℝ)..π,F (2*sin x))/π := by
  rw [fundamental_integral,← intervalIntegral.integral_of_le zero_le_one]
  have e (x : ℝ) (hx : x ∈ uIcc 0 1) : ‖1-fourier 1 (x:Torus)‖ = 2*sin (π*x) := by
    rw [uIcc_of_le zero_le_one] at hx
    have he : fourier (-1) (x:Torus) = Complex.exp (-(↑(π*x):ℂ)*Complex.I + -(↑(π*x):ℂ)*Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; ring
    have n : ‖1-fourier 1 (x:Torus)‖=‖1-fourier (-1) (x:Torus)‖ := by
      rw [fourier_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
    rw [n,he,chord_formula,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
      (by nlinarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]))]
  rw [intervalIntegral.integral_congr (f := fun x : ℝ => F ‖1-fourier 1 (x:Torus)‖)
    (g := fun x => F (2*sin (π*x))) (fun x hx => congrArg F (e x hx))]
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1) (fun x => F (2*sin x)) pi_ne_zero
  simpa [smul_eq_mul,div_eq_inv_mul] using h

theorem exceptional_chord_gain :
    0 < ∫ w : Torus,(1-‖1-fourier 1 w‖/2)*
      (|1-‖1-fourier 1 w‖^2|-‖1-fourier 1 w‖) ∂torusHaar := by
  let f (x : ℝ) := (1-sin x)*(|1-(2*sin x)^2|-2*sin x)
  let g (x : ℝ) := (1-sin x)*((2*sin x)^2-1-2*sin x)
  let h (x : ℝ) := (1-sin x)*(|1-(2*sin x)^2|+(1-(2*sin x)^2))
  let q (x : ℝ) := 2*(1-x)*(1-4*x^2)
  have split (x) : f x=g x+h x := by dsimp [f,g,h]; ring
  have gc : Continuous g := by dsimp [g]; fun_prop
  have hc : Continuous h := by dsimp [h]; fun_prop
  have qc : Continuous q := by dsimp [q]; fun_prop
  have nonnegative (x) : 0≤h x := mul_nonneg (sub_nonneg.mpr (sin_le_one _)) (by linarith only [neg_le_abs (1-(2*sin x)^2)])
  have major (x : ℝ) (hx : x ∈ Icc 0 (1/2)) : q x ≤ h x := by
    have sx := sin_le hx.1
    have sn := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith only [hx.2,pi_gt_three])
    have xp : 0≤1-4*x^2 := by nlinarith only [sq_nonneg x,mul_nonneg hx.1 (sub_nonneg.mpr hx.2),hx.2]
    have cmp : 1-4*x^2 ≤ 1-(2*sin x)^2 := by nlinarith only [pow_le_pow_left₀ sn sx 2]
    dsimp only [h,q]; rw [abs_of_nonneg (xp.trans cmp)]
    have p := mul_le_mul (sub_le_sub_left sx 1) cmp xp (sub_nonneg.mpr (sin_le_one x))
    linarith only [p]
  have lower : (∫ x in (0:ℝ)..1/2,q x) ≤ ∫ x in (0:ℝ)..1/2,h x :=
    intervalIntegral.integral_mono_on (by norm_num) (qc.intervalIntegrable ..) (hc.intervalIntegrable ..) major
  have qmean : (∫ x in (0:ℝ)..1/2,q x)=13/24 := by
    let Q (x : ℝ) := 2*x-x^2-(8/3)*x^3+2*x^4
    have hd (z : ℝ) : HasDerivAt Q (q z) z := by
      dsimp only [Q,q]
      convert ((((hasDerivAt_id z).const_mul 2).sub ((hasDerivAt_id z).pow 2)).sub (((hasDerivAt_id z).pow 3).const_mul (8/3))).add (((hasDerivAt_id z).pow 4).const_mul 2) using 1 <;> (try funext x) <;> simp [Pi.sub_apply, Pi.add_apply, Pi.pow_apply] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (qc.intervalIntegrable ..)]
    norm_num [Q]
  rw [qmean] at lower
  have sym (x) : h (π-x)=h x := by simp [h,sin_pi_sub]
  have right : (∫ x in (π-1/2)..π,h x)=∫ x in (0:ℝ)..1/2,h x := by
    have subst := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1/2) h π
    simpa [sym] using subst.symm
  have middle := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := h) (by linarith only [pi_gt_three] : (1/2:ℝ) ≤ π-1/2) nonnegative
  have join₁ := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (a := 0) (b := 1/2))
    (hc.intervalIntegrable (μ := volume) (a := 1/2) (b := π-1/2))
  have join₂ := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (a := 0) (b := π-1/2))
    (hc.intervalIntegrable (μ := volume) (a := π-1/2) (b := π))
  have mass : (∫ x in (0:ℝ)..π,g x)=2*π-22/3 := by
    have eq (x) : g x=6*sin x^2-1-sin x-4*sin x^3 := by dsimp [g]; ring
    simp_rw [eq]
    have i₂ : IntervalIntegrable (fun x => 6*sin x^2) volume 0 π := (by fun_prop : Continuous _).intervalIntegrable ..
    have i₁ := continuous_sin.intervalIntegrable (μ := volume) (a := 0) (b := π)
    have i₃ : IntervalIntegrable (fun x => 4*sin x^3) volume 0 π := (by fun_prop : Continuous _).intervalIntegrable ..
    rw [intervalIntegral.integral_sub (f := fun x => 6*sin x^2-1-sin x) ((i₂.sub intervalIntegrable_const).sub i₁) i₃,
      intervalIntegral.integral_sub (f := fun x => 6*sin x^2-1) (i₂.sub intervalIntegrable_const) i₁,
      intervalIntegral.integral_sub i₂ intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_sin_sq,integral_sin_pow (n := 1),integral_sin,intervalIntegral.integral_const]
    simp [integral_sin]; ring
  have positive : 0<∫ x in (0:ℝ)..π,f x := by
    simp_rw [split]; rw [intervalIntegral.integral_add (gc.intervalIntegrable ..) (hc.intervalIntegrable ..),mass]
    linarith only [lower,right,middle,join₁,join₂,pi_gt_d6]
  have dist := chord_distribution (fun u => (1-u/2)*(|1-u^2|-u))
  rw [dist]; apply div_pos _ pi_pos; simpa [f] using positive

end Littlewood.Diagrams
