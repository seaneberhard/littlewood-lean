module

public import Littlewood.ShiftKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The chord metric and the cancellation estimate for the Abel-regularized
nonpositive Fourier projection on the circle. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

theorem chord_formula (t : ℝ) :
    ‖1 - Complex.exp (-(t:ℂ)*Complex.I + -(t:ℂ)*Complex.I)‖ = 2*|Real.sin t| := by
  have h : Complex.exp (-(t:ℂ)*Complex.I) * Complex.exp ((t:ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  have he : 1 - Complex.exp (-(t:ℂ)*Complex.I + -(t:ℂ)*Complex.I) =
      Complex.exp (-(t:ℂ)*Complex.I) * (Complex.exp ((t:ℂ)*Complex.I)-Complex.exp (-(t:ℂ)*Complex.I)) := by
    rw [Complex.exp_add,mul_sub,h]
  have hs := congrArg norm (Complex.ofReal_sin t)
  simp only [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hs
  rw [he,norm_mul,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul, norm_sub_rev]
  norm_num at hs
  simp only [Complex.ofReal_neg, neg_mul] at *
  linarith

theorem fourier_chord_bounds (z : Torus) :
    4*‖z‖ ≤ ‖1-fourier (-1) z‖ ∧ ‖1-fourier (-1) z‖ ≤ 2*Real.pi*‖z‖ := by
  obtain ⟨t, rfl⟩ := (AddCircle.equivIoc (1:ℝ) (-1/2)).symm.surjective z
  change 4*‖((t:ℝ):Torus)‖ ≤ _ ∧ _ ≤ 2*Real.pi*‖((t:ℝ):Torus)‖
  have ht : |(t:ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have hnorm := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := (t:ℝ)) one_ne_zero).mpr (by simpa using ht)
  have he : fourier (-1) ((t:ℝ):Torus) =
      Complex.exp (-(↑(Real.pi*(t:ℝ)):ℂ)*Complex.I + -(↑(Real.pi*(t:ℝ)):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  change 4*‖((t:ℝ):Torus)‖ ≤ ‖1-fourier (-1) ((t:ℝ):Torus)‖ ∧
    ‖1-fourier (-1) ((t:ℝ):Torus)‖ ≤ 2*Real.pi*‖((t:ℝ):Torus)‖
  rw [hnorm,he,chord_formula]
  have habs : |Real.pi*(t:ℝ)| = Real.pi*|(t:ℝ)| := by rw [abs_mul,abs_of_pos Real.pi_pos]
  have hlo := Real.mul_abs_le_abs_sin (x := Real.pi*(t:ℝ)) (by rw [habs]; nlinarith [Real.pi_pos])
  have hhi := Real.abs_sin_le_abs (x := Real.pi*(t:ℝ))
  rw [habs] at hlo hhi
  rw [show 2/Real.pi*(Real.pi*|(t:ℝ)|) = 2*|(t:ℝ)| by field_simp] at hlo
  constructor
  · nlinarith [Real.pi_pos]
  · linarith

def abelDenom (r : ℝ) (z : Torus) : ℂ := 1 - (r:ℂ)*fourier (-1) z

def abelKernel (r : ℝ) (z : Torus) : ℂ := (abelDenom r z)⁻¹

theorem abelDenom_radial {r : ℝ} (hr : 0 ≤ r) (z : Torus) : 1-r ≤ ‖abelDenom r z‖ := by
  simpa [abelDenom,norm_mul,norm_character,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    using norm_sub_norm_le (1:ℂ) ((r:ℂ)*fourier (-1) z)

theorem abelDenom_angular {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (z : Torus) : 2*‖z‖ ≤ ‖abelDenom r z‖ := by
  have he : 1-fourier (-1) z = abelDenom r z - (((1-r:ℝ):ℂ)*fourier (-1) z) := by
    unfold abelDenom; push_cast; ring
  have h := norm_sub_le (abelDenom r z) (((1-r:ℝ):ℂ)*fourier (-1) z)
  rw [← he,norm_mul,norm_character,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr')] at h
  linarith [(fourier_chord_bounds z).1,abelDenom_radial hr z]

theorem abelKernel_continuous {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : Continuous (abelKernel r) :=
  (continuous_const.sub (continuous_const.mul (fourier (-1)).continuous)).inv₀
    (fun z => norm_pos_iff.mp ((sub_pos.mpr hr').trans_le (abelDenom_radial hr z)))

private theorem character_dist (a b : Torus) :
    ‖fourier (-1) a-fourier (-1) b‖ ≤ 2*Real.pi*dist a b := by
  have he : fourier (-1) a = fourier (-1) (a-b)*fourier (-1) b := by
    conv_lhs => rw [← sub_add_cancel a b]
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [he,show fourier (-1) (a-b)*fourier (-1) b-fourier (-1) b =
    (fourier (-1) (a-b)-1)*fourier (-1) b by ring,norm_mul,norm_character,mul_one,norm_sub_rev,dist_eq_norm]
  exact (fourier_chord_bounds _).2

/-- Uniform in the radial parameter. The cutoff distance is twice the atom radius. -/
theorem abelKernel_difference {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {x y c : Torus}
    (hy : dist y c ≤ d) (hx : 2*d ≤ dist x c) (hxc : 0 < dist x c) :
    ‖abelKernel r (x-y)-abelKernel r (x-c)‖ ≤ Real.pi*d / (dist x c)^2 := by
  have hxy : dist x c ≤ 2*dist x y := by linarith [dist_triangle x y c]
  have h₁ := abelDenom_angular hr hr' (x-y)
  have h₂ := abelDenom_angular hr hr' (x-c)
  rw [← dist_eq_norm] at h₁ h₂
  have ha : 0 < ‖abelDenom r (x-y)‖ := by linarith
  have hb : 0 < ‖abelDenom r (x-c)‖ := by linarith
  have he : abelDenom r (x-c)-abelDenom r (x-y) =
      (r:ℂ)*(fourier (-1) (x-y)-fourier (-1) (x-c)) := by unfold abelDenom; ring
  have hd : dist (x-y) (x-c) = dist y c := by rw [dist_eq_norm,dist_eq_norm,show x-y-(x-c) = -(y-c) by abel,norm_neg]
  have hn := character_dist (x-y) (x-c)
  rw [hd] at hn
  rw [abelKernel,abelKernel,inv_sub_inv (norm_pos_iff.mp ha) (norm_pos_iff.mp hb),norm_div,norm_mul,he,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  apply (div_le_div_iff₀ (mul_pos ha hb) (sq_pos_of_pos hxc)).mpr
  have hnum : r*‖fourier (-1) (x-y)-fourier (-1) (x-c)‖ ≤ 2*Real.pi*d :=
    (mul_le_of_le_one_left (norm_nonneg _) hr').trans (hn.trans (by gcongr))
  have hden := mul_le_mul (hxy.trans h₁) h₂ (by positivity) ha.le
  nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg (dist x c)),
    mul_le_mul_of_nonneg_left hden (mul_nonneg Real.pi_pos.le ((dist_nonneg (x := y) (y := c)).trans hy))]

end Littlewood
