module

public import Littlewood.EqualChordCalculus

@[expose] public section

/-! The two single-scale bounds from Lemma 4.16 on interval diagrams.
A cubic lower Taylor polynomial for the inverse square root, centred at
9/16, gives a seventh-degree lower polynomial for the inverse hyperbolic sine. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood.Diagrams
namespace IntervalScale

private def poly (x : ℝ) :=
  (62159/62500)*x+(-7132/46875)*x^3+(3648/78125)*x^5+(-1024/109375)*x^7

private theorem poly_le_arsinh {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : poly x ≤ arsinh x := by
  let k (v : ℝ) := 4/5*(1-v/2+3*v^2/8-5*v^3/16)
  let z (s : ℝ) := (16*s^2-9)/25
  have d (s : ℝ) : HasDerivAt poly (k (z s)) s := by
    have h := ((((hasDerivAt_id s).const_mul (62159/62500)).add (((hasDerivAt_id s).pow 3).const_mul (-7132/46875))).add
      (((hasDerivAt_id s).pow 5).const_mul (3648/78125))).add (((hasDerivAt_id s).pow 7).const_mul (-1024/109375))
    convert! h using 1; simp [k,z]; ring
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : k (z s) ≤ (√(1+s^2))⁻¹ := by
    let v := z s
    have su := pow_le_pow_left₀ hs.1 hs.2 2
    have vu : v ≤ 1 := by dsimp [v,z]; norm_num only [one_pow] at su; linarith only [su]
    have pos : 0<√(1+s^2) := sqrt_pos.mpr (by positivity)
    have nn : 0 ≤ 140-56*v+35*v^2-25*v^3 := by
      nlinarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ 35-25*v by linarith only [vu]),vu]
    have id : 1-(1+s^2)*(k v)^2=v^4*(140-56*v+35*v^2-25*v^3)/256 := by
      dsimp [v,k,z]; ring
    have sq : (k v*√(1+s^2))^2 ≤ 1 := by
      rw [mul_pow,sq_sqrt (by positivity)]
      linarith only [id,div_nonneg (mul_nonneg (by positivity : 0 ≤ v^4) nn) (by norm_num : (0:ℝ) ≤ 256)]
    rw [← one_div,le_div_iff₀ pos]
    nlinarith only [sq,sq_nonneg (k v*√(1+s^2)-1)]
  let F (s : ℝ) := arsinh s-poly s
  have deriv (s : ℝ) := (hasDerivAt_arsinh s).sub (d s)
  have mono : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => (√(1+s^2))⁻¹-k (z s)) (convex_Icc ..)
      (fun s _ => (deriv s).continuousAt.continuousWithinAt) (fun s _ => (deriv s).hasDerivWithinAt)
    exact fun s hs => sub_nonneg.mpr (bound s (interior_subset hs))
  have c := mono (by simp) hx hx.1
  have zero : F 0=0 := by norm_num [F,poly]
  rw [zero] at c; exact sub_nonneg.mp c

private theorem interval_sample (large : Bool) :
    let s : ℝ := if large then 1 else 1/2
    (if large then (3.2:ℝ) else 1.85) < exp (intervalLayer s⁻¹) := by
  intro s
  let c : ℝ := if large then 1.1633 else 0.6179
  have sp : s ∈ Ioc (0:ℝ) 1 := by cases large <;> norm_num [s]
  have cp : 0 ≤ c := by cases large <;> norm_num [c]
  have num : (if large then (3.2:ℝ) else 1.85) < ∑ j ∈ Finset.range 10,c^j/j.factorial := by
    cases large <;> norm_num [c,Finset.sum_range_succ,Nat.factorial]
  apply (num.trans_le (sum_le_exp_of_nonneg cp 10)).trans_le
  apply exp_le_exp.mpr
  rw [(intervalLayer_formula (inv_pos.mpr sp.1)).2]
  have eq (v : Torus) : ‖1-fourier 1 v‖/s⁻¹/2=s*EqualChord.halfChord v := by dsimp [EqualChord.halfChord]; rw [div_inv_eq_mul]; ring
  simp_rw [eq]
  have ci {f : Torus → ℝ} (c : Continuous f) := c.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have wc : Continuous fun v => s*EqualChord.halfChord v := continuous_const.mul EqualChord.halfChord_continuous
  have pc : Continuous poly := by unfold poly; fun_prop
  apply le_trans _ (integral_mono (ci (continuous_const.mul (pc.comp wc))) (ci (continuous_const.mul (continuous_arsinh.comp wc)))
    (fun v => mul_le_mul_of_nonneg_left (poly_le_arsinh ⟨mul_nonneg sp.1.le (EqualChord.halfChord_mem v).1,by
      simpa only [one_mul] using mul_le_mul sp.2 (EqualChord.halfChord_mem v).2 (EqualChord.halfChord_mem v).1 zero_le_one⟩) (by norm_num : (0:ℝ) ≤ 2)))
  change c ≤ ∫ v : Torus,(fun a => 2*poly (s*(a/2))) ‖1-fourier 1 v‖ ∂torusHaar
  rw [chord_distribution (fun a => 2*poly (s*(a/2))),le_div_iff₀ pi_pos]
  have form (v : ℝ) : 2*poly (s*(2*sin v/2))=(2*(62159/62500)*s)*sin v+(2*(-7132/46875)*s^3)*sin v^3+
      (2*(3648/78125)*s^5)*sin v^5+(2*(-1024/109375)*s^7)*sin v^7 := by unfold poly; ring
  simp_rw [form]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  have m5 := integral_sin_pow_odd (n := 2)
  have m7 := integral_sin_pow_odd (n := 3)
  norm_num [Finset.prod_range_succ] at m5 m7
  rw [m5,m7]; cases large <;> norm_num [s,c] <;> linarith only [pi_lt_d6]

end IntervalScale

theorem Diagram.interval_logLayer (G : Diagram) (h : G.IsInterval) {s : ℝ} (sp : 0<s) :
    G.logLayer s=intervalLayer s := by
  obtain ⟨d,law⟩ := G.interval_norm_law h
  let f (w : UnitAddTorus Bool) := kernel ‖intervalModel w‖ s
  change (∫ w,kernel ‖G.eval w‖ s ∂productHaar Bool)=∫ w,f w ∂productHaar Bool
  exact (integral_congr_ae (law.mono fun w hw => congrArg (kernel · s) hw)).trans
    (integral_pullback (g := f) (shear_preserving d) (intervalLayer_formula sp).1.aestronglyMeasurable)

namespace IntervalScale

private theorem interval_measure (G : Diagram) (h : G.IsInterval) {s : ℝ} (sp : 0<s) :
    G.regularizedMahler (s^2)=exp (intervalLayer s⁻¹) := by
  rw [G.regularizedMahler_sq sp,G.interval_logLayer h sp,← intervalLayer_reciprocal sp,exp_add]
  have lg : 2*log s=log (s^2) := by rw [log_pow]; norm_num
  rw [lg,exp_log (sq_pos_of_pos sp),mul_comm]

end IntervalScale

theorem Diagram.interval_auxiliary_scales (G : Diagram) (h : G.IsInterval) :
    1.85 < G.regularizedMahler (1/4) ∧ 3.2 < G.regularizedMahler 1 := by
  have a := IntervalScale.interval_measure G h (by norm_num : (0:ℝ)<1/2)
  have b := IntervalScale.interval_measure G h zero_lt_one
  norm_num only [show ((1/2:ℝ)^2)=1/4 by norm_num] at a
  rw [one_pow] at b
  have lo : 1.85 < exp (intervalLayer 2) := by simpa using IntervalScale.interval_sample false
  have hi : 3.2 < exp (intervalLayer 1) := by simpa using IntervalScale.interval_sample true
  exact ⟨lo.trans_eq a.symm,hi.trans_eq (by simpa using b.symm)⟩

end Littlewood.Diagrams
