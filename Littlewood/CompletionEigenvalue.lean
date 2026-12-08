module

public import Littlewood.GeometricCompletion

@[expose] public section

/-! The scaled endpoint matrix in the proof of Proposition 2.32 has trace
r²+|σ₀|²+|σ₁|² and determinant of squared modulus |σ₀σ₁|². -/
noncomputable section
open Real Polynomial
open scoped ComplexConjugate
namespace Littlewood
open Diagrams.Quadrature

theorem largeRoot_scale {H : ℝ} (hp : 0<H) (S P : ℝ) :
    H*largeRoot S P=largeRoot (H*S) (H^2*P) := by
  dsimp only [largeRoot]
  rw [show (H*S)^2-4*(H^2*P)=H^2*(S^2-4*P) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
  ring

theorem SquareCompletion.endpoint {T S u : ℝ} {z₀ z₁ : ℂ} (C : SquareCompletion T S u z₀ z₁) (ul : u<1) :
    let H := 1-u
    let a := z₀/(H:ℂ)
    let b := conj C.b
    let c := C.a
    let d := -conj (z₁/(H:ℂ))
    H*largeRoot ((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2)) (‖a*d-b*c‖^2)=
      twoTerm (T-u*S) ‖z₀‖ ‖z₁‖ := by
  intro H a b c d
  have hp : 0<H := sub_pos.mpr ul
  have hn : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have nr : ‖(H:ℂ)‖=H := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have lengths : ‖C.a‖^2+‖C.b‖^2=(T-u*S)/H-u/H^2*(‖z₀‖^2+‖z₁‖^2) := C.lengths
  have trace : H*((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2))=(T-u*S)+‖z₀‖^2+‖z₁‖^2 := by
    dsimp only [a,b,c,d]; simp only [norm_div,norm_neg,Complex.norm_conj,nr]
    rw [show (‖z₀‖/H)^2+‖C.a‖^2+(‖C.b‖^2+(‖z₁‖/H)^2)=(‖z₀‖^2+‖z₁‖^2)/H^2+(‖C.a‖^2+‖C.b‖^2) by ring,lengths]
    field_simp [hp.ne']; dsimp only [H]; ring
  have cross : C.a*conj C.b= -(u:ℂ)/H^2*z₀*conj z₁ := by simpa only [H,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_pow,neg_div] using C.cross
  have det : (H:ℂ)*(a*d-b*c)= -z₀*conj z₁ := by
    dsimp only [a,b,c,d]; rw [map_div₀,Complex.conj_ofReal,mul_comm (conj C.b) C.a,cross]
    field_simp [hn]; dsimp only [H]; push_cast; ring
  have normdet := congrArg norm det
  simp only [norm_mul,nr,norm_neg,Complex.norm_conj] at normdet
  rw [largeRoot_scale hp,trace,← mul_pow,normdet,twoTerm_root]

end Littlewood
