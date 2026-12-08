module

public import Littlewood.StripCoordinates
public import Littlewood.EndpointEigenvalue

@[expose] public section

/-! The reflected two-polynomial bounds on the strip fibres in Lemma 4.16. -/
noncomputable section
open Polynomial MeasureTheory Real
open scoped ComplexConjugate
namespace Littlewood.Diagrams.Strip

def gap (i j : ℕ) (w : ℂ) : ℂ[X] := X^i-C w*X^j

def rayCoeff (i j k : ℕ) (w : ℂ) : ℂ :=
  (if i=k then 1 else 0)-(if j=k then w else 0)

def squareMean (n i j : ℕ) (c w : ℂ) (s : ℝ) :=
  geometricMean torusHaar (polynomialSquare (numerator n i j c w) +
    polynomialSquare (C (s:ℂ)*(1-X^n)))

private theorem degrees {n i j : ℕ} (il : i ≤ n) (jl : j ≤ n) (a c w : ℂ) :
    (numerator n i j c w).natDegree ≤ n ∧ (C a*(1-X^n):ℂ[X]).natDegree ≤ n := by
  have o : (1:ℂ[X]).natDegree ≤ n := by simp
  have x : (X^n:ℂ[X]).natDegree ≤ n := by simp
  have u : (1-X^n:ℂ[X]).natDegree ≤ n := (natDegree_sub_le ..).trans (max_le o x)
  refine ⟨(natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans u)
    (by simpa using il))) ((natDegree_C_mul_le ..).trans (by simpa using jl))),(natDegree_C_mul_le ..).trans u⟩

private theorem zero_gap (i j : ℕ) (w : ℂ) : (gap i j w).eval 0=rayCoeff i j 0 w := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [gap,rayCoeff,hi,hj,zero_pow]

private theorem at_gap (i j k : ℕ) (w : ℂ) : (gap i j w).coeff k=rayCoeff i j k w := by
  by_cases hi : i=k <;> by_cases hj : j=k <;> simp [gap,rayCoeff,Polynomial.coeff_sub,coeff_C_mul,coeff_X_pow,hi,hj,eq_comm]

private theorem normSq_cast (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem parallelogram (a b : ℂ) :
    (‖a‖^2+‖b‖^2)/2=‖(a+b)/2‖^2+‖(a-b)/2‖^2 := by
  simp only [norm_div,Complex.norm_ofNat,div_pow]
  linarith only [parallelogram_law_with_norm ℝ a b]

/-- The two ray coefficients at the boundary determine the off-diagonal gain. -/
theorem boundary_lower {n i j : ℕ} (np : 0<n) (il : i ≤ n) (jl : j ≤ n) (c w : ℂ) {s : ℝ} (sp : 0<s) :
    let u := rayCoeff i j 0 w
    let v := rayCoeff i j n w
    (s+‖u+v‖/2)^2 + ‖c+(u-v)/2‖^2 ≤ squareMean n i j c w s := by
  intro u v
  let P := numerator n i j c w
  let Q : ℂ[X] := C (s:ℂ)*(1-X^n)
  have deg := degrees il jl (s:ℂ) c w
  have bound := reflected_trace_bound P Q deg.1 deg.2
  have form : P=C c*(1-X^n)+gap i j w := by dsimp [P,numerator,gap]; ring
  have p0 : P.eval 0=c+u := by rw [form,eval_add,zero_gap]; simp [u,zero_pow np.ne']
  have pn : P.coeff n= -c+v := by rw [form,coeff_add,coeff_C_mul,Polynomial.coeff_sub,coeff_one,coeff_X_pow,at_gap]; simp [v,np.ne']
  have q0 : Q.eval 0=(s:ℂ) := by simp [Q,zero_pow np.ne']
  have qn : Q.coeff n= -(s:ℂ) := by simp [Q,coeff_C_mul,Polynomial.coeff_sub,coeff_one,coeff_X_pow,np.ne']
  dsimp only at bound
  rw [p0,pn,q0,qn] at bound
  have off : conj (c+u)*conj (-(s:ℂ))+conj (s:ℂ)*(-conj (-c+v))= -(s:ℂ)*conj (u+v) := by
    simp only [map_add,map_neg,Complex.conj_ofReal]; ring
  have sm : ‖(s:ℂ)‖=s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
  rw [off,norm_mul,norm_neg,sm,Complex.norm_conj] at bound
  simp only [map_neg,norm_neg,Complex.norm_conj,sm] at bound
  have para := parallelogram (c+u) (-c+v)
  rw [show (c+u+(-c+v))/2=(u+v)/2 by ring,show (c+u-(-c+v))/2=c+(u-v)/2 by ring,norm_div] at para
  norm_num only [Complex.norm_ofNat] at para
  change _ ≤ geometricMean torusHaar (polynomialSquare P+polynomialSquare Q)
  linarith only [bound,para]

private theorem rotate (c z u : ℂ) (s : ℝ) :
    ‖conj c*z+(s:ℂ)*u‖^2+‖-(s:ℂ)*z+c*u‖^2=(‖c‖^2+s^2)*(‖z‖^2+‖u‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,normSq_cast]
  simp only [Complex.ofReal_pow,map_add,map_mul,map_neg,
    Complex.conj_ofReal,Complex.conj_conj]; ring

/-- Moving the first interior monomial to degree zero after a unitary rotation
gives a triangular endpoint matrix. Scaling clears its square-root denominators. -/
theorem interior_lower {n i j : ℕ} (ip : 0 < i) (jp : 0 < j) (il : i<n) (jl : j<n) (ne : i ≠ j)
    (c w : ℂ) (wu : ‖w‖=1) {s : ℝ} (sp : 0<s) :
    let b := s^2+‖c‖^2
    b+s+s^2/(2*b) < squareMean n i j c w s := by
  intro b
  have bp : 0<b := by dsimp [b]; positivity
  let k := min i j
  let A : ℂ[X] := C (b:ℂ)*(1-X^n)+C (conj c)*gap i j w
  let B : ℂ[X] := C (-(s:ℂ))*gap (i-k) (j-k) w
  have gd {a d : ℕ} : (gap a d w).natDegree ≤ max a d := by
    apply natDegree_sub_le_of_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))
  have ad : A.natDegree ≤ n := (natDegree_add_le ..).trans (max_le (degrees il.le jl.le (b:ℂ) c w).2
    ((natDegree_C_mul_le ..).trans ((gd (a := i) (d := j)).trans (max_le il.le jl.le))))
  have bd : B.natDegree < n := (natDegree_C_mul_le ..).trans_lt
    ((gd (a := i-k) (d := j-k)).trans_lt (max_lt (by omega) (by omega)))
  have np : 0<n := ip.trans il
  have a0 : A.eval 0=(b:ℂ) := by simp [A,zero_gap,rayCoeff,ip.ne',jp.ne',np.ne']
  have an : A.coeff n= -(b:ℂ) := by simp [A,coeff_add,coeff_C_mul,Polynomial.coeff_sub,coeff_one,coeff_X_pow,at_gap,rayCoeff,il.ne,jl.ne,np.ne']
  have b0 : ‖B.eval 0‖=s := by
    rcases lt_or_gt_of_ne ne with e|e
    · have pos : j-i ≠ 0 := by omega
      simp [B,k,min_eq_left e.le,zero_gap,rayCoeff,pos,Complex.norm_real,abs_of_pos sp]
    · have pos : i-j ≠ 0 := by omega
      simp [B,k,min_eq_right e.le,zero_gap,rayCoeff,pos,norm_mul,wu,Complex.norm_real,abs_of_pos sp]
  have fiber (x : Torus) :
      polynomialSquare A x+polynomialSquare B x=
        b*(polynomialSquare (numerator n i j c w) x+polynomialSquare (C (s:ℂ)*(1-X^n)) x) := by
    let z := fourier 1 x; let D := z^i-w*z^j; let U := 1-z^n
    have unit : ‖z‖=1 := norm_character 1 x
    have shift : z^k * (z^(i-k)-w*z^(j-k))=D := by
      dsimp [D]; rw [mul_sub,← pow_add,show k+(i-k)=i by dsimp [k]; omega,
        show z^k*(w*z^(j-k))=w*z^(k+(j-k)) by rw [pow_add]; ring,
        show k+(j-k)=j by dsimp [k]; omega]
    have cut : ‖-(s:ℂ)*(z^(i-k)-w*z^(j-k))‖=‖-(s:ℂ)*D‖ := by
      rw [← shift,norm_mul (-(s:ℂ)) (z^k*_),norm_mul (z^k),norm_pow,unit,one_pow,one_mul,norm_mul]
    have eqc : (b:ℂ)=(s:ℂ)^2+c*conj c := by
      change (((s^2+‖c‖^2:ℝ):ℂ))=_
      rw [Complex.ofReal_add,normSq_cast,Complex.ofReal_pow]
    have h := rotate c (c*U+D) ((s:ℂ)*U) s
    rw [show conj c*(c*U+D)+(s:ℂ)*((s:ℂ)*U)=(b:ℂ)*U+conj c*D by rw [eqc]; ring,
      show -(s:ℂ)*(c*U+D)+c*((s:ℂ)*U)= -(s:ℂ)*D by ring,← cut,add_comm (‖c‖^2) (s^2)] at h
    simpa only [polynomialSquare,A,B,numerator,gap,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,
      z,U,D,b,add_sub_assoc] using h
  have gm : geometricMean torusHaar (polynomialSquare A+polynomialSquare B)=b*squareMean n i j c w s := by
    have eq : polynomialSquare A+polynomialSquare B=fun x => b*((polynomialSquare (numerator n i j c w)+polynomialSquare (C (s:ℂ)*(1-X^n))) x) := funext fiber
    rw [eq,geometricMean_scale bp.le]; rfl
  have strict := reflected_trace_strict A B ad bd.le
  dsimp only at strict
  rw [a0,an,coeff_eq_zero_of_natDegree_lt bd,gm] at strict
  have bn : ‖(b:ℂ)‖=b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
  simp only [map_zero,map_neg,neg_neg,mul_zero,zero_add,Complex.conj_ofReal,norm_zero,norm_mul,Complex.norm_conj,b0,bn] at strict
  have lo := strict (by nlinarith only [sq_pos_of_pos sp])
  apply (mul_lt_mul_iff_right₀ bp).mp
  field_simp [bp.ne'] at lo ⊢
  linarith only [lo]

end Littlewood.Diagrams.Strip
