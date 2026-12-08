module

public import Littlewood.TwoTermMahler

@[expose] public section

/-! The logarithmic derivative in Proposition 2.31(c) and its monotonicity. -/
noncomputable section
open Real Set
namespace Littlewood

def twoTermSlope (T a b : ℝ) := T/√((T+(a+b)^2)*(T+(a-b)^2))

private theorem log_twoTerm_deriv {T : ℝ} (tp : 0<T) (a b : ℝ) :
    HasDerivAt (fun s => log (twoTerm s a b)) (1/√((T+(a+b)^2)*(T+(a-b)^2))) T := by
  let P := T+(a+b)^2
  let M := T+(a-b)^2
  let d := √(P*M)
  let S := T+a^2+b^2
  have pp : 0<P := add_pos_of_pos_of_nonneg tp (sq_nonneg _)
  have mp : 0<M := add_pos_of_pos_of_nonneg tp (sq_nonneg _)
  have dp : 0<d := sqrt_pos.mpr (mul_pos pp mp)
  have sp : 0<S := by dsimp [S]; positivity
  have deriv : HasDerivAt (fun s => log (twoTerm s a b)) (((1+(1*M+P*1)/(2*d))/2)/((S+d)/2)) T := by
    have h₁ := (((hasDerivAt_id T).add_const (a^2)).add_const (b^2)).add
      ((((hasDerivAt_id T).add_const ((a+b)^2)).mul ((hasDerivAt_id T).add_const ((a-b)^2))).sqrt (show P*M≠0 from (mul_pos pp mp).ne'))
    exact (h₁.div_const 2).log (show (S+d)/2 ≠ 0 by positivity)
  convert deriv using 1
  change 1/d=_
  have id : P+M=2*S := by dsimp [P,M,S]; ring
  field_simp [dp.ne',show S+d ≠ 0 by positivity]; linear_combination (-2*d)*id

theorem log_twoTerm_log_deriv (s a b : ℝ) :
    HasDerivAt (fun u => log (twoTerm (exp u) a b)) (twoTermSlope (exp s) a b) s := by
  have h := (log_twoTerm_deriv (exp_pos s) a b).comp s (hasDerivAt_exp s)
  simpa only [twoTermSlope,Function.comp_def,one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using h

theorem monotone_twoTermSlope (a b : ℝ) : MonotoneOn (fun T => twoTermSlope T a b) (Ioi 0) := by
  have form (T : ℝ) (tp : 0<T) : twoTermSlope T a b =
      1/√((1+(a+b)^2/T)*(1+(a-b)^2/T)) := by
    dsimp only [twoTermSlope]
    rw [show (T+(a+b)^2)*(T+(a-b)^2)=T^2*((1+(a+b)^2/T)*(1+(a-b)^2/T)) by field_simp; ring,
      sqrt_mul (sq_nonneg _),sqrt_sq tp.le]
    field_simp
  intro s hs t ht st; change twoTermSlope s a b ≤ twoTermSlope t a b; rw [form s hs,form t ht]
  apply one_div_le_one_div_of_le (by have : 0<t := ht; positivity)
  apply sqrt_le_sqrt
  have p := div_le_div_of_nonneg_left (sq_nonneg (a+b)) hs st
  have m := div_le_div_of_nonneg_left (sq_nonneg (a-b)) hs st
  have tp : 0<t := ht; have sp : 0<s := hs
  exact mul_le_mul (add_le_add_right p 1) (add_le_add_right m 1) (by positivity) (by positivity)

end Littlewood
