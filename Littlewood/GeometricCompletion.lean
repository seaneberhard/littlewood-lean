module

public import Littlewood.EndpointEigenvalue
public import Littlewood.TwoTermMahler

@[expose] public section

/-! The completion of squares and endpoint eigenvalue in Proposition 2.32.
Here H=1−u and T=t², S=s². -/
noncomputable section
open Real Polynomial
open scoped ComplexConjugate
namespace Littlewood
open Diagrams.Quadrature

theorem scalar_factor {R : ℝ} {c : ℂ} (h : 2*‖c‖ ≤ R) :
    ∃ a b : ℂ,a*conj b=c ∧ ‖a‖^2+‖b‖^2=R := by
  have rp : 0 ≤ R := by linarith only [h,norm_nonneg c]
  by_cases z : c=0
  · refine ⟨(√R:ℝ),0,by simp [z],?_⟩
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt rp]
  let h₁ := √(R+2*‖c‖)
  let h₂ := √(R-2*‖c‖)
  let a := (h₁+h₂)/2
  let b := (h₁-h₂)/2
  have p : h₁^2=R+2*‖c‖ := sq_sqrt (by positivity)
  have m : h₂^2=R-2*‖c‖ := sq_sqrt (sub_nonneg.mpr h)
  have ab : a*b=‖c‖ := by dsimp only [a,b]; linear_combination (p-m)/4
  have both : a^2+b^2=R := by dsimp only [a,b]; linear_combination (p+m)/2
  have nz := norm_ne_zero_iff.mpr z
  refine ⟨(a:ℂ),(b:ℂ)*conj c/‖c‖,?_,?_⟩
  · simp only [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_conj]
    have eq : (a:ℂ)*b=(‖c‖:ℂ) := by exact_mod_cast ab
    rw [← mul_div_assoc, ← mul_assoc, eq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr nz)]
  · simp only [norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg c),mul_div_cancel_right₀ _ nz,sq_abs,both]


private theorem cv (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

structure SquareCompletion (T S u : ℝ) (z₀ z₁ : ℂ) where
  a : ℂ
  b : ℂ
  cross : a*conj b= -(u/(1-u)^2:ℝ)*z₀*conj z₁
  lengths : ‖a‖^2+‖b‖^2=(T-u*S)/(1-u)-u/(1-u)^2*(‖z₀‖^2+‖z₁‖^2)

theorem square_completion {T S u : ℝ} {z₀ z₁ : ℂ} (up : 0 ≤ u) (ul : u<1)
    (budget : u*(T-u*S+(‖z₀‖+‖z₁‖)^2) ≤ T-u*S) : Nonempty (SquareCompletion T S u z₀ z₁) := by
  let H := 1-u
  let β := u/H^2
  let R := (T-u*S)/H-β*(‖z₀‖^2+‖z₁‖^2)
  have hp : 0<H := sub_pos.mpr ul
  have bp : 0 ≤ β := div_nonneg up (sq_nonneg _)
  let C : ℂ := -(β:ℂ)*z₀*conj z₁
  have nc : ‖C‖=β*‖z₀‖*‖z₁‖ := by dsimp only [C]; rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bp,Complex.norm_conj]
  have ok : 2*‖C‖ ≤ R := by
    rw [nc]; dsimp only [R,β]
    have eq : (T-u*S)/H-u/H^2*(‖z₀‖^2+‖z₁‖^2)=((T-u*S)*H-u*(‖z₀‖^2+‖z₁‖^2))/H^2 := by field_simp
    rw [eq,show 2*(u/H^2*‖z₀‖*‖z₁‖)=(2*u*‖z₀‖*‖z₁‖)/H^2 by ring,div_le_div_iff_of_pos_right (pow_pos hp 2)]
    dsimp only [H]; linarith only [budget]
  obtain ⟨a,b,hc,hl⟩ := scalar_factor ok
  exact ⟨⟨a,b,hc,hl⟩⟩

theorem SquareCompletion.identity {T S u : ℝ} {z₀ z₁ : ℂ} (C : SquareCompletion T S u z₀ z₁)
    (ul : u<1) (q w v : ℂ) (wv : ‖w‖=‖v‖) :
    let k := z₀*w+z₁*v
    T*‖w‖^2+‖q+k‖^2=u*(S*‖w‖^2+‖q‖^2)+(1-u)*(‖q+k/(1-u:ℝ)‖^2+‖C.a*w+C.b*v‖^2) := by
  intro k
  let H := 1-u
  have hp : H ≠ 0 := (sub_pos.mpr ul).ne'
  have hn : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  let β := u/H^2
  let r := (T-u*S)/H
  have ab : C.a*conj C.b= -(β:ℂ)*z₀*conj z₁ := by simpa only [β,H,Complex.ofReal_neg] using C.cross
  have ba := congrArg (starRingEnd ℂ) ab
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_conj] at ba
  have lens : C.a*conj C.a+C.b*conj C.b=(r:ℂ)-(β:ℂ)*(z₀*conj z₀+z₁*conj z₁) := by
    have e : ‖C.a‖^2+‖C.b‖^2=r-β*(‖z₀‖^2+‖z₁‖^2) := C.lengths
    simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,cv] using congrArg Complex.ofReal e
  have wq : v*conj v=w*conj w := by rw [← cv,← cv,wv]
  have balance : ‖C.a*w+C.b*v‖^2=r*‖w‖^2-β*‖k‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,cv,k,map_add,map_mul]
    linear_combination w*conj w*lens+w*conj v*ab+v*conj w*ba+
      (C.b*conj C.b+(β:ℂ)*z₁*conj z₁)*wq
  have shift : ‖q+k‖^2-u*‖q‖^2-H*‖q+k/(H:ℂ)‖^2= -(u/H)*‖k‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,cv,map_add,map_div₀,Complex.conj_ofReal]
    rw [show (u:ℂ)=1-(H:ℂ) by dsimp only [H]; push_cast; ring]
    field_simp; ring
  rw [balance]
  change T*‖w‖^2+‖q+k‖^2=u*(S*‖w‖^2+‖q‖^2)+H*(‖q+k/(H:ℂ)‖^2+(r*‖w‖^2-β*‖k‖^2))
  have hr : H*r=T-u*S := by dsimp only [r]; field_simp
  have hb : H*β=u/H := by dsimp only [β]; field_simp
  linear_combination shift-‖w‖^2*hr+‖k‖^2*hb

end Littlewood
