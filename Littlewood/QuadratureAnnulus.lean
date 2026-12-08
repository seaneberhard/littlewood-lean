module

public import Littlewood.AnnularQuadrature
public import Littlewood.QuadratureMargins

@[expose] public section

/-! The actual zero-free quartics in the proof of (4.11), for both
test families and both geometric mean scales. -/
noncomputable section
open Real MeasureTheory Polynomial
open scoped ComplexConjugate
namespace Littlewood.Diagrams.Quadrature

def affineLaurent (a : ℝ) (c w : ℂ) : ℂ := a+c*w+conj c/w

private theorem realpart_bound {r : ℝ} {w : ℂ} (hw : r=‖w‖) (small : 2/3 ≤ r) (large : r ≤ 3/2)
    (a : ℝ) (c : ℂ) : a-(13/6)*‖c‖ ≤ (affineLaurent a c w).re := by
  have rp : 0<r := by linarith
  have h : r+r⁻¹ ≤ 13/6 := by
    rw [← mul_le_mul_iff_of_pos_right rp,add_mul,inv_mul_cancel₀ rp.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr large)]
  have lower (u : ℂ) := Complex.re_le_norm (-u)
  have h₁ := lower (c*w)
  have h₂ := lower (conj c/w)
  simp only [Complex.neg_re,norm_neg,norm_mul,norm_div,Complex.norm_conj,← hw,div_eq_mul_inv,norm_inv] at h₁ h₂
  simp only [affineLaurent,Complex.add_re,Complex.ofReal_re,div_eq_mul_inv]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h (norm_nonneg c)]

def affineQuadratic (a : ℝ) (c : ℂ) : ℂ[X] := C c*X^2+C (a:ℂ)*X+C (conj c)

theorem quadratic_eval (a : ℝ) (c : ℂ) {w : ℂ} (nz : w ≠ 0) :
    (affineQuadratic a c).eval w=w*affineLaurent a c w := by
  simp only [affineQuadratic,eval_add,eval_mul,eval_C,eval_X,eval_pow,affineLaurent]; field_simp; ring

private theorem quadratic_degree (a : ℝ) (c : ℂ) : (affineQuadratic a c).natDegree ≤ 2 := by
  unfold affineQuadratic
  apply (natDegree_add_le ..).trans (max_le ?_ ?_)
  · apply (natDegree_add_le ..).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le ..).trans (natDegree_X_pow_le 2)
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · simp

def quartic (equal boost : Bool) (T base : ℝ) (c : ℂ) : ℂ[X] :=
  let p := T+offset equal
  let q := slope equal
  affineQuadratic (p+2*q) (-q)*affineQuadratic (T+base) c-C ((correction equal boost*T:ℝ):ℂ)*X^2

private theorem quartic_degree (equal boost : Bool) (T base : ℝ) (c : ℂ) :
    (quartic equal boost T base c).natDegree ≤ 4 := by
  unfold quartic
  apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (add_le_add (quadratic_degree ..) (quadratic_degree ..))
  · exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le 2).trans (by decide))

theorem quartic_nonzero (equal boost : Bool) {T base : ℝ} {c w : ℂ} (t : 36/25 ≤ T)
    (bound : ‖c‖ ≤ 4) (constant : 2*‖c‖ ≤ base) (small : 2/3 ≤ ‖w‖) (large : ‖w‖ ≤ 3/2) :
    (quartic equal boost T base c).eval w ≠ 0 := by
  have zp : 0<‖w‖ := by linarith
  have nz := norm_ne_zero_iff.mp zp.ne'
  let p := T+offset equal
  let q := slope equal
  let g := correction equal boost
  have qp : 0 ≤ q := by cases equal <;> norm_num [q,slope]
  have gp : 0 ≤ g := by cases equal <;> cases boost <;> norm_num [g,correction]
  let A := affineLaurent (p+2*q) (-q) w
  let B := affineLaurent (T+base) c w
  have d₁ := realpart_bound rfl small large (p+2*q) (-(q:ℂ))
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg qp] at d₁
  have d₂ := realpart_bound rfl small large (T+base) c
  have a : p-q/6 ≤ ‖A‖ := by have hr : A.re ≤ ‖A‖ := Complex.re_le_norm _; linarith only [d₁,hr]
  have b : T-2/3 ≤ ‖B‖ := by have hr : B.re ≤ ‖B‖ := Complex.re_le_norm _; linarith only [d₂,hr,bound,constant]
  have pa : 0 ≤ p-q/6 := by cases equal <;> dsimp [p,offset,q,slope] <;> linarith only [t]
  have gap : g*T<(p-q/6)*(T-2/3) := by
    cases equal <;> cases boost <;> dsimp [g,correction,p,offset,q,slope] <;> nlinarith only [t,sq_nonneg (T-36/25)]
  have ne : A*B ≠ ((g*T:ℝ):ℂ) := by
    intro eq; have h := congrArg norm eq
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg gp (by linarith only [t]))] at h
    exact (not_le_of_gt gap) ((mul_le_mul a b (by linarith only [t]) (norm_nonneg A)).trans_eq h)
  have id : (quartic equal boost T base c).eval w=w^2*(A*B-(g*T:ℝ)) := by
    simp only [quartic,eval_sub,eval_mul,eval_C,eval_X,eval_pow,quadratic_eval _ _ nz,Complex.ofReal_mul]
    dsimp only [A,B,g,p,q]; ring
  rw [id]; exact mul_ne_zero (pow_ne_zero 2 nz) (sub_ne_zero.mpr ne)

/-- Integrate this per-parameter estimate over y in the circle. The
choices (base,c) encode |(1−w)(1+y)|² and |1+y−w|² respectively. -/
theorem test_quartic_quadrature (equal boost later : Bool) (y : ℂ) (hy : ‖y‖=1) :
    let v := 1+y
    let base := if equal then 2*‖v‖^2 else ‖v‖^2+1
    let c : ℂ := if equal then -(‖v‖^2:ℝ) else -conj v
    let p := quartic equal boost ((time later)^2) base c
    (quadraturePoints.map fun x => log ‖p.eval x‖).sum/16 ≤
      (∫ x : Torus,log ‖p.eval (fourier 1 x)‖ ∂torusHaar)+log (1+(2/3:ℝ)^16)/4 := by
  intro v base c p
  have vt : ‖v‖ ≤ 2 := (norm_add_le 1 y).trans (by rw [norm_one,hy]; norm_num)
  have wt : 36/25 ≤ (time later)^2 := by
    have t : 6/5 ≤ time later := by cases later <;> dsimp [time] <;> apply (le_div_iff₀ (by positivity)).mpr <;> linarith only [exp_one_lt_d9]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/5) t 2
    norm_num at h; exact h
  have bc : ‖c‖ ≤ 4 ∧ 2*‖c‖ ≤ base := by
    cases equal <;> simp only [c,base,if_false,if_true,Bool.false_eq_true,norm_neg,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖v‖:ℝ))] <;> constructor <;> nlinarith [sq_nonneg (‖v‖-1),norm_nonneg v,pow_le_pow_left₀ (norm_nonneg v) vt 2]
  have nz (w : ℂ) (hs : 2/3 ≤ ‖w‖) (hl : ‖w‖ ≤ 3/2) : p.eval w ≠ 0 := quartic_nonzero _ _ wt bc.1 bc.2 hs hl
  apply annular_quartic_bound
  · intro h; exact nz 1 (by norm_num) (by norm_num) (by rw [h]; simp)
  · exact quartic_degree ..
  · intro a ha
    have root : p.eval a=0 := (mem_roots'.mp ha).2
    by_cases lo : ‖a‖ ≤ 2/3
    · exact Or.inl lo
    by_cases hi : 3/2 ≤ ‖a‖
    · exact Or.inr hi
    exact False.elim (nz a (le_of_not_ge lo) (le_of_not_ge hi) root)

end Littlewood.Diagrams.Quadrature
