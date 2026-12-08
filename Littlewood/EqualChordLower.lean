module

public import Littlewood.EqualChordCalculus

@[expose] public section

/-! A polynomial lower bound on the time-integrated equal-chord logarithm.
The derivative is 8(1-u), where 2x u² + u = 2x and u ≥ 0.  A degree-seven
rational majorant for u gives a lower bound whose circle integral uses
only the first eight sine moments. All coefficients are checked in Lean. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood.Diagrams.EqualChord

private def majorant (x : ℝ) :=
  (7/12500) + (200399/100000)*x + (3151/50000)*x^2 + (-21829/2000)*x^3 +
    (1377129/50000)*x^4 + (-164797/5000)*x^5 + (497531/25000)*x^6 + (-60703/12500)*x^7

private def lowerPolynomial (x : ℝ) :=
  -2 + (24986/3125)*x + (-200399/25000)*x^2 + (-3151/18750)*x^3 + (21829/1000)*x^4 +
    (-1377129/31250)*x^5 + (164797/3750)*x^6 + (-497531/21875)*x^7 + (60703/12500)*x^8

/-- The substitutions parametrize the two halves of the unit interval.
After clearing denominators each certificate has nonnegative coefficients. -/
private theorem on_halves (f : ℝ → ℝ)
    (lo : ∀ y : ℝ,0 ≤ y → 0 ≤ f (y/(2*(1+y))))
    (hi : ∀ y : ℝ,0 ≤ y → 0 ≤ f ((1+2*y)/(2*(1+y))))
    (endpt : 0 ≤ f 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ f x := by
  rcases hx.2.lt_or_eq with lt|eq
  · by_cases h : x<1/2
    · let y := x/(1/2-x)
      have yp : 0 ≤ y := div_nonneg hx.1 (by linarith only [h])
      have hy : y*(1/2-x)=x := div_mul_cancel₀ _ (by linarith only [h])
      have par : y/(2*(1+y))=x := (div_eq_iff (by positivity)).mpr (by linarith only [hy])
      rw [← par]; exact lo y yp
    · let y := (x-1/2)/(1-x)
      have yp : 0 ≤ y := div_nonneg (by linarith only [h]) (sub_nonneg.mpr lt.le)
      have hy : y*(1-x)=x-1/2 := div_mul_cancel₀ _ (by linarith only [lt])
      have par : (1+2*y)/(2*(1+y))=x := (div_eq_iff (by positivity)).mpr (by linarith only [hy])
      rw [← par]; exact hi y yp
  · exact eq ▸ endpt

set_option maxHeartbeats 3000000 in
private theorem certificates {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ majorant x ∧ 0 ≤ 2*x*(majorant x)^2+majorant x-2*x := by
  constructor
  · apply on_halves majorant _ _ _ hx
    all_goals first | (solve | norm_num [majorant]) | (intro y hy; dsimp [majorant]; field_simp; ring_nf; positivity)
  · apply on_halves (fun v => 2*v*(majorant v)^2+majorant v-2*v) _ _ _ hx
    all_goals first | (intro y hy; dsimp [majorant]; field_simp; ring_nf; positivity) | norm_num [majorant]

private theorem majorizes {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    4*x/(1+√(1+16*x^2)) ≤ majorant x := by
  let r := √(1+16*x^2)
  let u := 4*x/(1+r)
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have den : 0<1+r := by positivity
  have up : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hx.1) den.le
  have root : r^2=1+16*x^2 := sq_sqrt (by positivity)
  have eq : 2*x*u^2+u-2*x=0 := by dsimp only [u]; field_simp; linear_combination -2*x*root
  obtain ⟨mp,mc⟩ := certificates hx
  change u ≤ _
  by_contra! lt
  have ps : 0< (u-majorant x)*(1+2*x*(u+majorant x)) := mul_pos (sub_pos.mpr lt)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by norm_num) hx.1) (add_nonneg up mp)))
  linarith only [eq,mc,ps]

private theorem lower_deriv (x : ℝ) :
    HasDerivAt lowerPolynomial (8*(1-majorant x)) x := by
  have monomial (c : ℝ) (n : ℕ) := ((hasDerivAt_id x).pow n).const_mul c
  have d₁ := (hasDerivAt_const x (-2:ℝ)).add ((hasDerivAt_id x).const_mul (24986/3125))
  have d₃ := (d₁.add (monomial (-200399/25000) 2)).add (monomial (-3151/18750) 3)
  have d₅ := (d₃.add (monomial (21829/1000) 4)).add (monomial (-1377129/31250) 5)
  have d₇ := (d₅.add (monomial (164797/3750) 6)).add (monomial (-497531/21875) 7)
  convert! d₇.add (monomial (60703/12500) 8) using 1
  simp [majorant]; ring

private theorem time_deriv (x : ℝ) :
    HasDerivAt timeIntegral (8*(1-4*x/(1+√(1+16*x^2)))) x := by
  let R (v : ℝ) := √(1+16*v^2)
  have pos : 0<1+16*x^2 := by positivity
  have rp : 0<R x := sqrt_pos.mpr pos
  have den : 0<1+R x := by positivity
  have dr := (((((hasDerivAt_id x).pow 2).const_mul 16).const_add 1).sqrt pos.ne')
  have d := (((((dr.const_add 1).div_const 2).log (div_pos den (by norm_num)).ne').const_mul 2).sub
    (dr.const_mul 2)).add ((hasDerivAt_id x).const_mul 8)
  convert! d using 1
  simp only [Pi.pow_apply,id_eq]
  dsimp only [R] at rp den
  field_simp [rp.ne',den.ne']; ring

private theorem lower_point {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : lowerPolynomial x ≤ timeIntegral x := by
  let D (z : ℝ) := timeIntegral z-lowerPolynomial z
  have d (z : ℝ) := (time_deriv z).sub (lower_deriv z)
  have mono : MonotoneOn D (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => _ - _) (convex_Icc ..)
      (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).hasDerivWithinAt)
    intro z hz
    have hz' := interior_subset hz
    linarith only [majorizes hz']
  have le := mono (by simp) hx hx.1
  have at_zero : D 0=0 := by norm_num [D,lowerPolynomial,timeIntegral]
  rw [at_zero] at le; exact sub_nonneg.mp le

theorem signal_lower : (0.6755:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,logSignal t := by
  rw [signal_integral.2]
  have tc : Continuous timeIntegral := by
    exact continuous_iff_continuousAt.mpr (fun x => (time_deriv x).continuousAt)
  have pc : Continuous lowerPolynomial := continuous_iff_continuousAt.mpr (fun x => (lower_deriv x).continuousAt)
  have ci {f : Torus → ℝ} (c : Continuous f) := c.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (integral_mono (ci (pc.comp halfChord_continuous)) (ci (tc.comp halfChord_continuous))
    (fun v => lower_point (halfChord_mem v)))
  change _ ≤ ∫ v : Torus,(fun a => lowerPolynomial (a/2)) ‖1-fourier 1 v‖ ∂torusHaar
  rw [chord_distribution (fun a => lowerPolynomial (a/2)),le_div_iff₀ pi_pos]
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have m4 := integral_sin_pow_even (n := 2)
  have m5 := integral_sin_pow_odd (n := 2)
  have m6 := integral_sin_pow_even (n := 3)
  have m7 := integral_sin_pow_odd (n := 3)
  have m8 := integral_sin_pow_even (n := 4)
  norm_num [Finset.prod_range_succ] at m4 m5 m6 m7 m8
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [lowerPolynomial,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,pow_one]
  norm_num <;> linarith only [m4,m5,m6,m7,m8,pi_gt_d6,pi_lt_d6]

end Littlewood.Diagrams.EqualChord
