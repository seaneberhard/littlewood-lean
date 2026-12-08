module

public import Littlewood.PolynomialMahler
public import Littlewood.MahlerAddition

@[expose] public section

/-! The matrix estimate (2.9) in its quadratic-form formulation. Apply
scalar Jensen to the two entries of the polynomial vector Φ(z)v, then
use superadditivity. On the circle the columns are orthogonal and have
the same squared norm. -/
noncomputable section
open Real Filter MeasureTheory Polynomial
open scoped ComplexConjugate
namespace Littlewood

def conjugateReflect (n : ℕ) (p : ℂ[X]) := reflect n (p.map (starRingEnd ℂ))

theorem conjugateReflect_zero (n : ℕ) (p : ℂ[X]) :
    (conjugateReflect n p).eval 0=conj (p.coeff n) := by
  rw [← coeff_zero_eq_eval_zero,conjugateReflect,coeff_reflect,revAt_zero,coeff_map]

theorem conjugateReflect_eval {n : ℕ} {p : ℂ[X]} (hn : p.natDegree ≤ n) {w : ℂ} (hw : ‖w‖=1) :
    (conjugateReflect n p).eval w=w^n*conj (p.eval w) := by
  have nz := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  letI := invertibleOfNonzero (inv_ne_zero nz)
  have unit : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  have inv : w⁻¹=conj w := inv_eq_of_mul_eq_one_right unit
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ n (p.map (starRingEnd ℂ)) (natDegree_map_le.trans hn)
  rw [invOf_eq_inv,inv_inv] at h
  change (conjugateReflect n p).eval w*w⁻¹^n=(p.map (starRingEnd ℂ)).eval w⁻¹ at h
  have right : (p.map (starRingEnd ℂ)).eval w⁻¹=conj (p.eval w) := by rw [inv,eval_map,eval₂_at_apply]
  rw [right] at h; rw [← h, inv_pow]; field_simp [pow_ne_zero n nz]

def polynomialSquare (p : ℂ[X]) (x : Torus) := ‖p.eval (fourier 1 x)‖^2

private theorem square_cont (p : ℂ[X]) : Continuous (polynomialSquare p) :=
  ((p.continuous.comp (fourier 1).continuous).norm).pow 2

private theorem square_log_pos_int (p : ℂ[X]) : Integrable (fun x => max (log (polynomialSquare p x)) 0) torusHaar := by
  have ct := square_cont p
  apply Integrable.mono' (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((measurable_log.comp ct.measurable).max measurable_const).aestronglyMeasurable)
  apply Eventually.of_forall; intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
  exact max_le (log_le_self (sq_nonneg _)) (sq_nonneg _)

theorem constant_square_le_mean (p : ℂ[X]) : ‖p.eval 0‖^2 ≤ geometricMean torusHaar (polynomialSquare p) := by
  classical
  by_cases hz : p=0
  · subst p; simp [geometricMean,polynomialSquare,finiteLog,NeZero.ne torusHaar]
  obtain ⟨nz,it,_⟩ := polynomial_log_mean p hz
  have eq (x) : log (polynomialSquare p x)=2*log ‖p.eval (fourier 1 x)‖ := by simp [polynomialSquare,log_pow]
  have good : finiteLog torusHaar (polynomialSquare p) := ⟨nz.mono fun x hx => pow_pos (norm_pos_iff.mpr hx) 2,
    by simp_rw [eq]; exact it.const_mul 2⟩
  rw [geometricMean,if_pos good]; simp_rw [eq]; rw [integral_const_mul,show (2:ℝ)=↑(2:ℕ) by norm_num,exp_nat_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← coeff_zero_eq_eval_zero]; exact (le_max_right ..).trans (extreme_coefficients_le_mahler p hz)

private theorem columns_norm (a b t u v : ℂ) (ht : ‖t‖=1) :
    ‖a*u+t*conj b*v‖^2+‖b*u-t*conj a*v‖^2=(‖a‖^2+‖b‖^2)*(‖u‖^2+‖v‖^2) := by
  have unit : t*conj t=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ht]; norm_num
  apply Complex.ofReal_injective
  push_cast
  have norm_sq (z : ℂ) : (‖z‖:ℂ)^2=z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp only [norm_sq,map_sub,map_add,map_mul,Complex.conj_conj]
  linear_combination (a*conj a+b*conj b)*v*conj v*unit

/-- For every unit vector (u,v), the squared norm of Φ(0)(u,v)
is at most M(|p|²+|q|²). Taking the supremum is exactly (2.9). -/
theorem reflected_endpoint_bound {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {u v : ℂ} (unit : ‖u‖^2+‖v‖^2=1) :
    ‖p.eval 0*u+conj (q.coeff n)*v‖^2+‖q.eval 0*u-conj (p.coeff n)*v‖^2 ≤
      geometricMean torusHaar (polynomialSquare p+polynomialSquare q) := by
  let A := p*C u+conjugateReflect n q*C v
  let B := q*C u-conjugateReflect n p*C v
  have av := constant_square_le_mean A
  have bv := constant_square_le_mean B
  have sub := geometricMean_add (square_cont A).measurable (square_cont B).measurable
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x => sq_nonneg _) (square_log_pos_int A) (square_log_pos_int B)
  have h := (add_le_add av bv).trans sub
  have eq : polynomialSquare A+polynomialSquare B=polynomialSquare p+polynomialSquare q := by
    funext x
    simp only [Pi.add_apply,polynomialSquare,A,B,eval_add,eval_sub,eval_mul,eval_C,conjugateReflect_eval hp (norm_character ..),conjugateReflect_eval hq (norm_character ..)]
    rw [columns_norm _ _ _ _ _ (by rw [norm_pow,norm_character,one_pow]),unit,mul_one]
  rw [eq] at h
  simpa only [A,B,eval_add,eval_mul,eval_sub,eval_C,conjugateReflect_zero] using h

end Littlewood
