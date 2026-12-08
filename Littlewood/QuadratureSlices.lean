module

public import Littlewood.QuadraticMean

@[expose] public section

/-! Evaluation of the y-slice of the two-variable integrand in (4.11).
All circle variables in the integral carry probability Haar measure. -/
noncomputable section
open Real MeasureTheory Polynomial
open scoped ComplexConjugate
namespace Littlewood.Diagrams.Quadrature

def polyAt (equal boost : Bool) (T : ℝ) (y : ℂ) :=
  let v := 1+y
  quartic equal boost T (if equal then 2*‖v‖^2 else ‖v‖^2+1) (if equal then -(‖v‖^2:ℝ) else -conj v)
def Dvalue (equal : Bool) (T u : ℝ) := T+offset equal+slope equal*u
def bCoeff (equal : Bool) (w : ℂ) : ℂ := if equal then 1-w else 1

theorem linear_square (a b w : ℂ) (hw : ‖w‖=1) :
    ((‖a+b*w‖^2:ℝ):ℂ)=affineLaurent (‖a‖^2+‖b‖^2) (conj a*b) w := by
  have unit : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  have cv (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [cv,affineLaurent,Complex.ofReal_add,cv,cv,div_eq_mul_inv,inv_eq_of_mul_eq_one_right unit]
  simp only [map_add,map_mul,Complex.conj_conj]; linear_combination b*conj b*unit

theorem chord_affine (p q : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    affineLaurent (p+2*q) (-(q:ℂ)) w=((p+q*‖1-w‖^2:ℝ):ℂ) := by
  have chord := linear_square 1 (-1) w hw
  simp only [norm_neg,norm_one,one_pow,map_one,one_mul,neg_one_mul,← sub_eq_add_neg] at chord
  simp only [Complex.ofReal_add,Complex.ofReal_mul,chord,affineLaurent,map_neg,map_one,Complex.conj_ofReal]
  push_cast; ring

theorem polynomial_on_circle (e b : Bool) (T : ℝ) (w y : ℂ) (hw : ‖w‖=1) :
    (polyAt e b T y).eval w=w^2*((Dvalue e T (‖1-w‖^2)*(T+‖1-w+bCoeff e w*y‖^2)-correction e b*T:ℝ):ℂ) := by
  have nz : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have denominator : affineLaurent (T+offset e+2*slope e) (-(slope e):ℂ) w=(Dvalue e T (‖1-w‖^2):ℂ) :=
    chord_affine (T+offset e) (slope e) w hw
  let v := 1+y
  have other : affineLaurent (T+(if e then 2*‖v‖^2 else ‖v‖^2+1)) (if e then -(‖v‖^2:ℝ) else -conj v) w=
      ((T+‖1-w+bCoeff e w*y‖^2:ℝ):ℂ) := by
    cases e
    · have h := linear_square v (-1) w hw
      simp only [norm_neg,norm_one,one_pow,mul_neg,mul_one,neg_one_mul,← sub_eq_add_neg] at h
      change affineLaurent (T+(‖v‖^2+1)) (-conj v) w=_
      rw [bCoeff,if_neg (by decide),one_mul,show 1-w+y=v-w by dsimp [v]; ring,Complex.ofReal_add,h]
      dsimp only [affineLaurent]; push_cast; ring
    · have h := linear_square v (-v) w hw
      have coeff : conj v*(-v)= -((‖v‖^2:ℝ):ℂ) := by rw [mul_neg,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rw [coeff,norm_neg] at h
      change affineLaurent (T+2*‖v‖^2) _ w=_
      simp only [bCoeff,if_true] at *
      rw [show 1-w+(1-w)*y=v+(-v)*w by dsimp [v]; ring,Complex.ofReal_add,h]
      dsimp only [affineLaurent]; push_cast; ring
  dsimp only [polyAt,quartic]
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_pow,eval_X,quadratic_eval _ _ nz,quadratic_eval _ _ nz,denominator,other]
  push_cast; ring

theorem slice_mean (e b : Bool) {T : ℝ} (hT : 1<T) (w : ℂ) (hw : ‖w‖=1) :
    (∫ y : Torus,log ‖(polyAt e b T (fourier 1 y)).eval w‖ ∂torusHaar)=log (nodeValue e b T (‖1-w‖^2)) := by
  let a := 1-w
  let v := bCoeff e w
  let u := ‖a‖^2
  let D := Dvalue e T u
  let g := correction e b
  let S := D*(T+‖a‖^2+‖v‖^2)-g*T
  let c : ℂ := D*(conj a*v)
  have uv : 0 ≤ u := sq_nonneg _
  have tp : 0<T := zero_lt_one.trans hT
  have dg : g<D := by cases e <;> cases b <;> dsimp [g,D,Dvalue,correction,offset,slope] <;> linarith only [hT,uv]
  have gp : 0 ≤ g := by cases e <;> cases b <;> norm_num [g,correction]
  have dp : 0<D := gp.trans_lt dg
  have cn : ‖c‖=D*(‖a‖*‖v‖) := by dsimp only [c]; rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp,Complex.norm_conj]
  have pos : 2*‖c‖<S := by rw [cn]; dsimp only [S]; nlinarith only [mul_pos tp (sub_pos.mpr dg),mul_nonneg dp.le (sq_nonneg (‖a‖-‖v‖))]
  have inside (y : Torus) : ‖(polyAt e b T (fourier 1 y)).eval w‖=‖affineLaurent S c (fourier 1 y)‖ := by
    rw [polynomial_on_circle _ _ _ _ _ hw,norm_mul,norm_pow,hw,one_pow,one_mul]
    apply congrArg norm
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,linear_square a v _ (norm_character ..)]
    dsimp only [affineLaurent,c,S]; push_cast
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
    dsimp only [D,g,u,a]; ring
  simp_rw [inside]; rw [log_affine_mean pos,cn]
  have beta : ‖v‖^2=secondSq e u := by cases e <;> simp [v,bCoeff,u,a,secondSq]
  dsimp only [nodeValue]; change log (largeRoot S ((D*(‖a‖*‖v‖))^2))=_
  rw [show (D*(‖a‖*‖v‖))^2=D^2*u*secondSq e u by dsimp only [u]; rw [← beta]; ring]
  dsimp only [S]; rw [beta]; rfl

end Littlewood.Diagrams.Quadrature
