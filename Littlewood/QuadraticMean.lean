module

public import Littlewood.QuadratureAnnulus

@[expose] public section

/-! The logarithmic mean of a strictly positive three-term Laurent
polynomial. This is the quadratic-root identity from Proposition 2.31(c). -/
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace Littlewood.Diagrams.Quadrature

theorem root_properties {S h : ℝ} (nn : 0 ≤ h) (pos : 2*h<S) :
    let L := largeRoot S (h^2)
    h<L ∧ L^2-S*L+h^2=0 := by
  intro L
  have s : 0<S := by linarith
  have disc : 0 ≤ S^2-4*h^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr pos.le) (add_nonneg s.le (mul_nonneg (by norm_num : (0:ℝ)≤2) nn))]
  have sq := sq_sqrt disc
  dsimp only [L,largeRoot]
  constructor
  · linarith only [pos,sqrt_nonneg (S^2-4*h^2)]
  · nlinarith only [sq]

theorem log_affine_mean {S : ℝ} {c : ℂ} (pos : 2*‖c‖<S) :
    (∫ y : Torus,log ‖affineLaurent S c (fourier 1 y)‖ ∂torusHaar)=log (largeRoot S (‖c‖^2)) := by
  let L := largeRoot S (‖c‖^2)
  obtain ⟨bnd,quad⟩ := root_properties (norm_nonneg _) pos
  change ‖c‖<L at bnd
  change L^2-S*L+‖c‖^2=0 at quad
  have lp := (norm_nonneg _).trans_lt bnd
  have nz : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lp.ne'
  let k : ℂ := -c/L
  have small : ‖k‖<1 := by
    dsimp only [k]; rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp,div_lt_one lp]; exact bnd
  have factor (y : Torus) : affineLaurent S c (fourier 1 y)=(L:ℂ)*(‖1-k*fourier 1 y‖^2:ℝ) := by
    let w := fourier 1 y
    have wc : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖w‖=1 from norm_character ..]; norm_num
    have q : (L:ℂ)^2-S*L+c*conj c=0 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; exact_mod_cast quad
    have inv : w⁻¹=conj w := inv_eq_of_mul_eq_one_right wc
    change (S:ℂ)+c*w+conj c/w=(L:ℂ)*((‖1-k*w‖^2:ℝ):ℂ)
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,div_eq_mul_inv,inv]
    simp only [k,map_sub,map_one,map_mul,map_div₀,map_neg,Complex.conj_ofReal]
    field_simp [nz]; linear_combination -(L:ℂ)*q - c*conj c*(L:ℂ)*(wc-1)
  have n (y : Torus) : 1-k*fourier 1 y ≠ 0 := by
    intro h; have e := congrArg norm (sub_eq_zero.mp h); rw [norm_one,norm_mul,norm_character,mul_one] at e; linarith
  have eval (y : Torus) : log ‖affineLaurent S c (fourier 1 y)‖=log L+2*log ‖1-k*fourier 1 y‖ := by
    rw [factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      log_mul lp.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr (n y))),log_pow]; norm_num
  have it : Integrable (fun y : Torus => log ‖1-k*fourier 1 y‖) torusHaar :=
    ((continuous_const.sub (continuous_const.mul (fourier 1).continuous)).norm.log
      (fun y => norm_ne_zero_iff.mpr (n y))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [eval]; rw [integral_add (integrable_const _) (it.const_mul 2),integral_const_mul,mean_log_small_character small _ (by decide)]; simp [L]

end Littlewood.Diagrams.Quadrature
