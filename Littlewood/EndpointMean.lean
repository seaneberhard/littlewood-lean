module

public import Littlewood.CauchyKernel
public import Littlewood.FiniteRigidity

@[expose] public section

/-! The sharp endpoint average in Lemma 2.25. The two endpoint
coefficient vectors may be different, with arbitrary phases. -/
noncomputable section
open Real MeasureTheory Finset
namespace Littlewood

theorem mean_unit_chord : (∫ x : Torus, ‖1-fourier (-1) x‖ ∂torusHaar) = 4/π := by
  rw [fundamental_integral,← intervalIntegral.integral_of_le zero_le_one]
  have eq (x : ℝ) (hx : x ∈ Set.uIcc 0 1) : ‖1-fourier (-1) (x:Torus)‖ = 2*sin (π*x) := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have he : fourier (-1) (x:Torus) = Complex.exp (-(↑(π*x):ℂ)*Complex.I + -(↑(π*x):ℂ)*Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; ring
    rw [he,chord_formula,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1) (by nlinarith [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]))]
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ pi_ne_zero,integral_sin]
  simp; ring

theorem positive_endpoints (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) (hz : ‖z‖ = 1) :
    (a+b)/2 * ‖1-z‖ ≤ ‖(a:ℂ)-b*z‖ := by
  have hu : z*(starRingEnd ℂ) z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have eq : (b:ℂ)-a*z = -z*(starRingEnd ℂ) ((a:ℂ)-b*z) := by
    simp only [map_sub,map_mul,Complex.conj_ofReal]; linear_combination -(b:ℂ)*hu
  have eqn : ‖(b:ℂ)-a*z‖ = ‖(a:ℂ)-b*z‖ := by rw [eq,norm_mul,norm_neg,hz,one_mul,Complex.norm_conj]
  have tri := norm_add_le ((a:ℂ)-b*z) ((b:ℂ)-a*z)
  rw [show (a:ℂ)-b*z+((b:ℂ)-a*z)=((a+b:ℝ):ℂ)*(1-z) by push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg ha hb),eqn] at tri
  linarith

private def phasePoint (z : ℂ) : Torus := ((-z.arg/(2*π):ℝ):Torus)

private theorem phasePoint_polar (z : ℂ) : (‖z‖:ℂ)*fourier (-1) (phasePoint z)=z := by
  calc
    _ = (‖z‖:ℂ)*Complex.exp ((z.arg:ℂ)*Complex.I) := by
      dsimp only [phasePoint]; rw [fourier_coe_apply]; congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]
    _ = z := Complex.norm_mul_exp_arg_mul_I _

/-- Translation absorbs both coefficient phases, also under any continuous
scalar function of the norm. -/
theorem endpoint_phase_integral (a b : ℂ) (F : ℝ → ℝ) :
    (∫ x : Torus,F ‖a+b*fourier (-1) x‖ ∂torusHaar)=
      ∫ x : Torus,F ‖(‖a‖:ℂ)-(‖b‖:ℂ)*fourier (-1) x‖ ∂torusHaar := by
  let u := phasePoint a
  let v := phasePoint (-b)
  let e (x : Torus) := fourier (-1) x
  have add (x y : Torus) : e (x+y)=e x*e y := by simp only [e,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have ha : (‖a‖:ℂ)*e u=a := phasePoint_polar a
  have hb : (‖b‖:ℂ)*e v= -b := by simpa only [norm_neg] using phasePoint_polar (-b)
  have eq (x : Torus) : a+b*e x = e u*((‖a‖:ℂ)-(‖b‖:ℂ)*e (x+(v-u))) := by
    have he : e u*e (x+(v-u))=e v*e x := by rw [← add,← add]; congr 1; abel
    linear_combination -ha + (e x)*hb + (‖b‖:ℂ)*he
  let g (x : Torus) := ‖(‖a‖:ℂ)-(‖b‖:ℂ)*e x‖
  have equal : (fun x : Torus => ‖a+b*e x‖) = fun x => g (x+(v-u)) := by
    funext x; rw [eq,norm_mul,norm_character,one_mul]
  change (∫ x,F ((fun x : Torus => ‖a+b*e x‖) x) ∂torusHaar)=∫ x,F (g x) ∂torusHaar
  rw [equal]; exact integral_add_right_eq_self (fun x => F (g x)) (v-u)

/-- A sharp lower bound for the mean of the two extreme terms. -/
theorem two_endpoint_mean (a b : ℂ) :
    2/π*(‖a‖+‖b‖) ≤ ∫ x : Torus, ‖a+b*fourier (-1) x‖ ∂torusHaar := by
  let e (x : Torus) := fourier (-1) x
  let g (x : Torus) := ‖(‖a‖:ℂ)-(‖b‖:ℂ)*e x‖
  rw [show (∫ x : Torus, ‖a+b*fourier (-1) x‖ ∂torusHaar)=∫ x,g x ∂torusHaar from endpoint_phase_integral a b id]
  have he : Continuous e := (fourier (T := (1:ℝ)) (-1)).continuous
  have hg : Continuous g := (continuous_const.sub (continuous_const.mul he)).norm
  have hh : Continuous (fun x : Torus => (‖a‖+‖b‖)/2*‖1-e x‖) := continuous_const.mul ((continuous_const.sub he).norm)
  have h := integral_mono (hh.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => positive_endpoints _ _ (norm_nonneg a) (norm_nonneg b) (e x) (norm_character ..))
  rw [integral_const_mul,show (∫ x, ‖1-e x‖ ∂torusHaar)=4/π from mean_unit_chord] at h
  exact (by ring : 2/π*(‖a‖+‖b‖)=(‖a‖+‖b‖)/2*(4/π)).le.trans h

/-- Nonzero integer endpoint vectors contribute at least 4/π on
averaging over the residue frequency and the angular variable. -/
theorem cyclic_endpoint_mean {N : ℕ} [NeZero N] (a b : ZMod N → ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    4/π ≤ (N:ℝ)⁻¹*∑ j : ZMod N, ∫ x : Torus,
      ‖ZMod.dft (fun n => (a n:ℂ)) j+ZMod.dft (fun n => (b n:ℂ)) j*fourier (-1) x‖ ∂torusHaar := by
  let A := ZMod.dft (fun n => (a n:ℂ))
  let B := ZMod.dft (fun n => (b n:ℂ))
  have bound := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ => two_endpoint_mean (A j) (B j))) (inv_nonneg.mpr (Nat.cast_nonneg N))
  have h1 := one_le_cyclicNorm a ha
  have h2 := one_le_cyclicNorm b hb
  rw [cyclicNorm_eq] at h1 h2
  rw [← mul_sum,sum_add_distrib] at bound
  apply le_trans _ bound
  change _ ≤ (N:ℝ)⁻¹*(2/π*((∑ j, ‖A j‖)+(∑ j, ‖B j‖)))
  change 1 ≤ (N:ℝ)⁻¹*∑ j, ‖A j‖ at h1
  change 1 ≤ (N:ℝ)⁻¹*∑ j, ‖B j‖ at h2
  have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2/π)
  convert hh using 1 <;> ring

end Littlewood
