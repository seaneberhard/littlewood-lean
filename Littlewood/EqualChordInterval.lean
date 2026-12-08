module

public import Littlewood.EqualChordCalculus

@[expose] public section

/-! The first three alternating terms give an upper bound for the
interval layer. Its first, third and fifth chord moments are exact. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood.Diagrams.EqualChord

private def upper (x : ℝ) := x-x^3/6+3*x^5/40

private theorem arsinh_upper {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : arsinh x ≤ upper x := by
  let k (z : ℝ) := 1-z^2/2+3*z^4/8
  have deriv (z : ℝ) : HasDerivAt upper (k z) z := by
    convert! (((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 6)).add
      ((((hasDerivAt_id z).pow 5).const_mul 3).div_const 40)) using 1 <;> simp [k,upper] <;> ring
  have bound (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : (√(1+z^2))⁻¹ ≤ k z := by
    have z2 := pow_le_pow_left₀ hz.1 hz.2 2
    norm_num only [one_pow] at z2
    have kp : 0 ≤ k z := by dsimp [k]; nlinarith only [z2,sq_nonneg (z^2)]
    have r := sqrt_pos.mpr (by positivity : 0<1+z^2)
    have s := sq_sqrt r.le
    have id : (k z)^2*(1+z^2)-1=z^6*(40-15*z^2+9*z^4)/64 := by dsimp [k]; ring
    have q : 0 ≤ 40-15*z^2+9*z^4 := by nlinarith only [z2,sq_nonneg (z^2)]
    have nn := div_nonneg (mul_nonneg (by positivity : 0 ≤ z^6) q) (by norm_num : (0:ℝ) ≤ 64)
    have sq : 1 ≤ (k z*√(1+z^2))^2 := by rw [mul_pow,sq_sqrt (by positivity)]; linarith only [id,nn]
    have ps := mul_nonneg kp r.le
    rw [← one_div,div_le_iff₀ r]
    nlinarith only [sq,ps]
  let D (z : ℝ) := upper z-arsinh z
  have d (z : ℝ) := (deriv z).sub (hasDerivAt_arsinh z)
  have mono : MonotoneOn D (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => k z-(√(1+z^2))⁻¹) (convex_Icc ..)
      (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).hasDerivWithinAt)
    exact fun z hz => sub_nonneg.mpr (bound z (interior_subset hz))
  have cmp := mono (by simp) hx hx.1
  have at_zero : D 0=0 := by norm_num [D,upper]
  rw [at_zero] at cmp; exact sub_nonneg.mp cmp

def intervalUpper (t : ℝ) := 4/π*(t-t^3/9+t^5/25)

theorem interval_upper {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : intervalLayer t⁻¹ ≤ intervalUpper t := by
  rw [(intervalLayer_formula (inv_pos.mpr ht.1)).2]
  have eq (v : Torus) : ‖1-fourier 1 v‖/t⁻¹/2=t*halfChord v := by dsimp [halfChord]; rw [div_inv_eq_mul]; ring
  simp_rw [eq]
  have ci {f : Torus → ℝ} (c : Continuous f) := c.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have wc : Continuous fun v => t*halfChord v := continuous_const.mul halfChord_continuous
  have uc : Continuous upper := by unfold upper; fun_prop
  apply (integral_mono (ci (continuous_const.mul (continuous_arsinh.comp wc))) (ci (continuous_const.mul (uc.comp wc))) (fun v =>
    mul_le_mul_of_nonneg_left (arsinh_upper ⟨mul_nonneg ht.1.le (halfChord_mem v).1,by
      simpa only [one_mul] using mul_le_mul ht.2 (halfChord_mem v).2 (halfChord_mem v).1 zero_le_one⟩) (by norm_num : (0:ℝ) ≤ 2))).trans
  change (∫ v : Torus,(fun a => 2*upper (t*(a/2))) ‖1-fourier 1 v‖ ∂torusHaar) ≤ _
  rw [chord_distribution (fun a => 2*upper (t*(a/2))),div_le_iff₀ pi_pos]
  have form (v : ℝ) : 2*upper (t*(2*sin v/2))=(2*t)*sin v+(-(t^3/3))*sin v^3+(3*t^5/20)*sin v^5 := by dsimp [upper]; ring
  simp_rw [form]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  have m3 := integral_sin_pow_odd (n := 1)
  have m5 := integral_sin_pow_odd (n := 2)
  norm_num [Finset.prod_range_succ] at m3 m5
  rw [m5]; norm_num [intervalUpper] <;> field_simp <;> ring_nf <;> rfl

theorem intervalUpper_integral : (∫ t in Ioc (0:ℝ) 1,intervalUpper t) ≤ 0.61 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have form (t : ℝ) : intervalUpper t=4/π*(t+(-1/9)*t^3+(1/25)*t^5) := by dsimp [intervalUpper]; ring
  simp_rw [form]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  norm_num <;> linarith only [pi_gt_d6]

end Littlewood.Diagrams.EqualChord
