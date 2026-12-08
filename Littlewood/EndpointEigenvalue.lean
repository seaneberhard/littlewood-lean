module

public import Littlewood.ReflectedPolynomials
public import Littlewood.QuadraticMean

@[expose] public section

/-! The endpoint matrix bound in trace and determinant form. -/
noncomputable section
open Complex Real MeasureTheory Polynomial
open scoped ComplexConjugate
namespace Littlewood
open Diagrams.Quadrature

private theorem norm_square_cast (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem gram_determinant (a b c d : ℂ) :
    (‖a‖^2+‖c‖^2)*(‖b‖^2+‖d‖^2)-‖conj a*b+conj c*d‖^2=‖a*d-b*c‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,norm_square_cast,map_add,map_mul,map_sub,Complex.conj_conj]
  ring

private theorem raw_endpoint {a b c d : ℂ} {K : ℝ}
    (ub : ∀ u v : ℂ,‖u‖^2+‖v‖^2=1 → ‖a*u+b*v‖^2+‖c*u+d*v‖^2 ≤ K)
    (u v : ℂ) (pos : 0<‖u‖^2+‖v‖^2) :
    ‖a*u+b*v‖^2+‖c*u+d*v‖^2 ≤ K*(‖u‖^2+‖v‖^2) := by
  let r := √(‖u‖^2+‖v‖^2)
  have rp : 0<r := sqrt_pos.mpr pos
  have sq : r^2=‖u‖^2+‖v‖^2 := sq_sqrt pos.le
  have nr : ‖(r:ℂ)‖=r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have normed : ‖u/r‖^2+‖v/r‖^2=1 := by
    rw [norm_div,norm_div,nr,div_pow,div_pow,← add_div,← sq,div_self (pow_ne_zero _ rp.ne')]
  have bound := ub _ _ normed
  simp_rw [← mul_div_assoc,← add_div,norm_div,nr,div_pow] at bound
  rw [← add_div,div_le_iff₀ (pow_pos rp _),sq] at bound
  exact bound

theorem two_by_two_endpoint {a b c d : ℂ} {K : ℝ}
    (ub : ∀ u v : ℂ,‖u‖^2+‖v‖^2=1 → ‖a*u+b*v‖^2+‖c*u+d*v‖^2 ≤ K) :
    largeRoot ((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2)) (‖a*d-b*c‖^2) ≤ K := by
  let A := ‖a‖^2+‖c‖^2
  let B := ‖b‖^2+‖d‖^2
  let g := conj a*b+conj c*d
  have det : A*B-‖g‖^2=‖a*d-b*c‖^2 := gram_determinant ..
  let R := √((A-B)^2+4*‖g‖^2)
  let L := (A+B+R)/2
  have top : largeRoot (A+B) (‖a*d-b*c‖^2)=L := by
    dsimp only [L,R,largeRoot]; rw [← det]; congr 3; ring
  change largeRoot (A+B) _ ≤ K; rw [top]
  by_cases gz : g=0
  · have r : R=|A-B| := by simp [R,gz,Real.sqrt_sq_eq_abs]
    have ka : A ≤ K := by simpa [A] using ub 1 0 (by norm_num)
    have kb : B ≤ K := by simpa [B] using ub 0 1 (by norm_num)
    dsimp only [L]; rw [r]; rcases le_total B A with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact (by ring : (A+B+(A-B))/2=A).le.trans ka
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; exact (by ring : (A+B+ -(A-B))/2=B).le.trans kb
  · let x := L-A
    have r : R^2=(A-B)^2+4*‖g‖^2 := sq_sqrt (by positivity)
    have eig : (L-A)*(L-B)=‖g‖^2 := by dsimp only [L]; linear_combination r/4
    have pos := add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr gz) 2) (sq_nonneg x)
    have test : ‖a*g+b*(x:ℂ)‖^2+‖c*g+d*(x:ℂ)‖^2=A*‖g‖^2+2*x*‖g‖^2+B*x^2 := by
      apply Complex.ofReal_injective
      simp only [A,B,g,Complex.ofReal_add,Complex.ofReal_mul,norm_square_cast,map_add,map_mul,Complex.conj_ofReal,Complex.conj_conj]
      push_cast; ring
    have nx : ‖(x:ℂ)‖^2=x^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have k := raw_endpoint ub g (x:ℂ) (by rwa [nx])
    rw [test,nx] at k
    apply (le_of_mul_le_mul_right _ pos)
    apply le_trans _ k
    dsimp only [x]; apply le_of_eq
    linear_combination (L-A)*eig

theorem reflected_root_bound {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    let a := p.eval 0
    let b := conj (q.coeff n)
    let c := q.eval 0
    let d := -conj (p.coeff n)
    largeRoot ((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2)) (‖a*d-b*c‖^2) ≤
      geometricMean torusHaar (polynomialSquare p+polynomialSquare q) := by
  intro a b c d; apply two_by_two_endpoint; intro u v huv
  simpa only [a,b,c,d,neg_mul,← sub_eq_add_neg] using reflected_endpoint_bound p q hp hq huv

/-- The largest Gram eigenvalue is at least half its trace plus the
modulus of its off-diagonal entry. -/
theorem reflected_trace_bound {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    let a := p.eval 0
    let b := conj (q.coeff n)
    let c := q.eval 0
    let d := -conj (p.coeff n)
    ((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2))/2 + ‖conj a*b+conj c*d‖ ≤
      geometricMean torusHaar (polynomialSquare p+polynomialSquare q) := by
  intro a b c d
  let A := ‖a‖^2+‖c‖^2
  let B := ‖b‖^2+‖d‖^2
  let g := conj a*b+conj c*d
  have det : A*B-‖g‖^2=‖a*d-b*c‖^2 := gram_determinant ..
  apply le_trans _ (reflected_root_bound p q hp hq)
  change (A+B)/2+‖g‖ ≤ (A+B+√((A+B)^2-4*‖a*d-b*c‖^2))/2
  have sq : (2*‖g‖)^2 ≤ (A+B)^2-4*‖a*d-b*c‖^2 := by linarith only [sq_nonneg (A-B),det]
  linarith only [le_sqrt_of_sq_le sq]

/-- Unequal diagonal entries give strict gain in the trace estimate. -/
theorem reflected_trace_strict {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    let a := p.eval 0
    let b := conj (q.coeff n)
    let c := q.eval 0
    let d := -conj (p.coeff n)
    ‖a‖^2+‖c‖^2 ≠ ‖b‖^2+‖d‖^2 →
    ((‖a‖^2+‖c‖^2)+(‖b‖^2+‖d‖^2))/2 + ‖conj a*b+conj c*d‖ <
      geometricMean torusHaar (polynomialSquare p+polynomialSquare q) := by
  intro a b c d ne
  let A := ‖a‖^2+‖c‖^2
  let B := ‖b‖^2+‖d‖^2
  let g := conj a*b+conj c*d
  have det : A*B-‖g‖^2=‖a*d-b*c‖^2 := gram_determinant ..
  apply lt_of_lt_of_le _ (reflected_root_bound p q hp hq)
  change (A+B)/2+‖g‖ < (A+B+√((A+B)^2-4*‖a*d-b*c‖^2))/2
  have sq : (2*‖g‖)^2 < (A+B)^2-4*‖a*d-b*c‖^2 := by
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (show A ≠ B from ne)),det]
  linarith only [lt_sqrt_of_sq_lt sq]

end Littlewood
