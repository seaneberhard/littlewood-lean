module

public import Littlewood.DiagramFaceFloors

@[expose] public section

/-! Applying the one-variable endpoint inequality a second time, now to
the polynomial P(v) + y Q(v) of Proposition 4.13(b). -/
noncomputable section
open MeasureTheory Real Polynomial Filter Finset
open scoped Classical ComplexConjugate
namespace Littlewood.Diagrams
open Quadrature

private theorem complex_twoTerm (a b : ℂ) {T : ℝ} (ht : 0<T) :
    exp (∫ y : Torus,log (T+‖a+b*fourier 1 y‖^2) ∂torusHaar)=twoTerm T ‖a‖ ‖b‖ := by
  let c := conj a*b
  let S := T+‖a‖^2+‖b‖^2
  have cn : ‖c‖=‖a‖*‖b‖ := by simp [c]
  have strict : 2*‖c‖<S := by rw [cn]; dsimp [S]; nlinarith only [ht,sq_nonneg (‖a‖-‖b‖)]
  have eval (y : Torus) : affineLaurent S c (fourier 1 y)=((T+‖a+b*fourier 1 y‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_add,linear_square _ _ _ (norm_character ..)]
    dsimp [S,c,affineLaurent]; push_cast; ring
  have eq (y : Torus) : ‖affineLaurent S c (fourier 1 y)‖=T+‖a+b*fourier 1 y‖^2 := by
    rw [eval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp_rw [← eq]; rw [log_affine_mean strict,cn,← twoTerm_root]; apply exp_log
  dsimp [twoTerm]; positivity

private theorem positive_log {f : Torus → ℝ} (c : Continuous f) (p : ∀ x,0<f x) : finiteLog torusHaar f :=
  ⟨.of_forall p,(c.log fun x => (p x).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩

/-- The normal-variable polynomial when the tangential phase is fixed. -/
def facePencil (P Q : SignedFace) (y : Torus) : ℂ[X] :=
  P.poly.map (Int.castRingHom ℂ) + Q.poly.map (Int.castRingHom ℂ)*C (fourier 1 y)

def pencilCoeff (P Q : SignedFace) (j : ℕ) (y : Torus) : ℂ :=
  (P.poly.coeff j : ℂ)+(Q.poly.coeff j : ℂ)*fourier 1 y

private theorem pencil_coeff (P Q : SignedFace) (j : ℕ) (y : Torus) :
    (facePencil P Q y).coeff j=pencilCoeff P Q j y := by
  simp [facePencil,pencilCoeff,coeff_mul_C]

private theorem pencil_eval (P Q : SignedFace) (v y : Torus) :
    (facePencil P Q y).eval (fourier 1 v)=P.value v+Q.value v*fourier 1 y := by
  simp [facePencil,SignedFace.value]

private def pencilMean (P Q : SignedFace) (T : ℝ) (y : Torus) :=
  exp (∫ v : Torus,log (T+‖(facePencil P Q y).eval (fourier 1 v)‖^2) ∂torusHaar)

private theorem pencil_disintegrate (P Q : SignedFace) {T : ℝ} (ht : 0<T) :
    finiteLog torusHaar (pencilMean P Q T) ∧
    geometricMean torusHaar (pencilMean P Q T)=geometricMean torusHaar (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖) := by
  let F (v y : Torus) := log (T+‖P.value v+Q.value v*fourier 1 y‖^2)
  have fc : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry,F]; apply Continuous.log
    · fun_prop
    · intro z; exact (add_pos_of_pos_of_nonneg ht (sq_nonneg _)).ne'
  have fi := fc.integrable_of_hasCompactSupport (μ := torusHaar.prod torusHaar) (HasCompactSupport.of_compactSpace _)
  have eq (y) : log (pencilMean P Q T y)=∫ v,F v y ∂torusHaar := by simp only [pencilMean,log_exp,pencil_eval]; rfl
  have good : finiteLog torusHaar (pencilMean P Q T) := ⟨.of_forall fun _ => exp_pos _,by simp_rw [eq]; exact fi.integral_prod_right⟩
  have yp (v) : 0<twoTerm T ‖P.value v‖ ‖Q.value v‖ := by dsimp [twoTerm]; positivity
  have yg := positive_log (show Continuous (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖) by dsimp [twoTerm]; fun_prop) yp
  have inner (v) : log (twoTerm T ‖P.value v‖ ‖Q.value v‖) = ∫ y,F v y ∂torusHaar := by
    rw [← complex_twoTerm _ _ ht,log_exp]
  refine ⟨good,?_⟩
  rw [geometricMean,if_pos good,geometricMean,if_pos yg]
  simp_rw [eq,inner]; exact congrArg exp (integral_integral_swap (f := F) fi).symm

private theorem top_le_mean {p : ℂ[X]} {k : ℕ} (deg : p.natDegree ≤ k) :
    ‖p.coeff k‖ ≤ geometricMean torusHaar (fun v : Torus => ‖p.eval (fourier 1 v)‖) := by
  by_cases nz : p=0
  · subst p; simp [geometricMean,finiteLog,NeZero.ne torusHaar]
  have data := polynomial_log_mean p nz
  have good : finiteLog torusHaar (fun v : Torus => ‖p.eval (fourier 1 v)‖) := ⟨data.1.mono fun _ h => norm_pos_iff.mpr h,data.2.1⟩
  rw [geometricMean,if_pos good]
  rcases deg.eq_or_lt with e|e
  · rw [← e,coeff_natDegree]; exact (le_max_left ..).trans (extreme_coefficients_le_mahler p nz)
  · rw [coeff_eq_zero_of_natDegree_lt e,norm_zero]; exact (exp_pos _).le

private theorem unit_pencil (a b : ℤ) (unit : a=1 ∨ a= -1 ∨ b=1 ∨ b= -1) :
    let f := fun y : Torus => ‖(a:ℂ)+b*fourier 1 y‖^2
    finiteLog torusHaar f ∧ 1 ≤ geometricMean torusHaar f := by
  intro f
  let V : ℂ[X] := C (a:ℂ)+C (b:ℂ)*X
  have at0 : V.coeff 0=(a:ℂ) := by simp [V]
  have at1 : V.coeff 1=(b:ℂ) := by rw [show V=C (a:ℂ)+C (b:ℂ)*X from rfl,Polynomial.coeff_add,Polynomial.coeff_C,coeff_C_mul_X]; norm_num
  have nz : V ≠ 0 := by
    intro e; rw [e] at at0 at1; simp only [coeff_zero,eq_comm (a := (0:ℂ)),Int.cast_eq_zero] at at0 at1
    omega
  have data := polynomial_log_mean V nz
  have eval (y : Torus) : V.eval (fourier 1 y)=(a:ℂ)+b*fourier 1 y := by simp [V]
  have good : finiteLog torusHaar f := ⟨data.1.mono fun y h => by rw [eval] at h; exact sq_pos_of_pos (norm_pos_iff.mpr h),
    by simpa only [f,← eval,log_pow,Nat.cast_ofNat] using data.2.1.const_mul 2⟩
  have floor : (1:ℝ) ≤ geometricMean torusHaar (fun y : Torus => ‖V.eval (fourier 1 y)‖) := by
    have dg : V.natDegree ≤ 1 := (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    have fg : finiteLog torusHaar (fun y : Torus => ‖V.eval (fourier 1 y)‖) := ⟨data.1.mono fun _ h => norm_pos_iff.mpr h,data.2.1⟩
    have ca : ‖(a:ℂ)‖ ≤ geometricMean torusHaar (fun y : Torus => ‖V.eval (fourier 1 y)‖) := by
      rw [geometricMean,if_pos fg,← at0]; exact (le_max_right ..).trans (extreme_coefficients_le_mahler V nz)
    have cb := top_le_mean dg
    rw [at1] at cb
    rcases unit with ha|ha|hb|hb
    · simpa only [ha,Int.cast_one,norm_one] using ca
    · simpa only [ha,Int.cast_neg,Int.cast_one,norm_neg,norm_one] using ca
    · simpa only [hb,Int.cast_one,norm_one] using cb
    · simpa only [hb,Int.cast_neg,Int.cast_one,norm_neg,norm_one] using cb
  refine ⟨good,?_⟩
  change _ ≤ geometricMean torusHaar (fun y => ‖(a:ℂ)+b*fourier 1 y‖^2)
  simp_rw [← eval]; rw [geometricMean_square (.of_forall fun y => norm_nonneg (V.eval (fourier 1 y)))]
  nlinarith only [floor,sq_nonneg (geometricMean torusHaar (fun y : Torus => ‖V.eval (fourier 1 y)‖)-1)]

def pencilDegree (P Q : SignedFace) := max P.poly.natDegree Q.poly.natDegree

private theorem pencil_degree (P Q : SignedFace) (y : Torus) : (facePencil P Q y).natDegree ≤ pencilDegree P Q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  rw [pencil_coeff,pencilCoeff,coeff_eq_zero_of_natDegree_lt ((le_max_left ..).trans_lt hj),
    coeff_eq_zero_of_natDegree_lt ((le_max_right ..).trans_lt hj)]; simp

def pencilInterior (P Q : SignedFace) :=
  (P.poly.support ∪ Q.poly.support).filter fun j => 0<j ∧ j<pencilDegree P Q

private theorem residual_coeff (P Q : SignedFace) (y : Torus) (n : ℕ) (hn : 0<n) (j : ℕ) :
    ((facePencil P Q y)-endpointPart n (facePencil P Q y) 1).coeff j =
      if j=0 ∨ j=n then 0 else pencilCoeff P Q j y := by
  let V := facePencil P Q y
  change (V-endpointPart n V 1).coeff j=_
  have e : conjugateReflect n (1:ℂ[X])=X^n := by simp [conjugateReflect,reflect_one]
  rw [endpointPart,e,mul_one,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C,coeff_C_mul_X_pow]
  by_cases z : j=0
  · subst j; simp [hn.ne,hn.ne',← coeff_zero_eq_eval_zero]
  by_cases h : j=n
  · subst j; simp [hn.ne',Ne.symm hn.ne']
  · simp [h,z,Ne.symm (show j ≠ n from h),Ne.symm (show j ≠ 0 from z),V,pencil_coeff]

/-- The interior-term branch of Proposition 4.13(b), with the actual
degree-zero and highest-degree coefficients on the right. -/
theorem pencil_interior_estimate (P Q : SignedFace) (interior : (pencilInterior P Q).Nonempty) {T : ℝ} (ht : 0<T) :
    let A := pencilCoeff P Q 0
    let B := pencilCoeff P Q (pencilDegree P Q)
    geometricMean torusHaar (fun y => twoTerm T ‖A y‖ ‖B y‖)+
      geometricMean torusHaar (fun y => T/(T+(‖A y‖+‖B y‖)^2)) ≤
      geometricMean torusHaar (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖) := by
  intro A B
  let n := pencilDegree P Q
  let X := pencilInterior P Q
  let k := X.max' interior
  have mem : k ∈ X := max'_mem ..
  obtain ⟨site,ak,bk⟩ := mem_filter.mp mem
  change 0<k at ak
  change k<n at bk
  have nz : 0<n := ak.trans bk
  let R (y : Torus) := facePencil P Q y-endpointPart n (facePencil P Q y) 1
  have rk (y) : (R y).coeff k=pencilCoeff P Q k y := by
    dsimp only [R]; rw [residual_coeff P Q y n nz]; simp [ak.ne',bk.ne]
  have rd (y) : (R y).natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
    dsimp only [R]; rw [residual_coeff P Q y n nz]; split
    · rfl
    · by_cases high : n<j
      · exact pencil_coeff P Q j y ▸ coeff_eq_zero_of_natDegree_lt ((pencil_degree P Q y).trans_lt high)
      have no : j ∉ P.poly.support ∪ Q.poly.support := fun h => (not_le_of_gt hj)
        (le_max' _ j (mem_filter.mpr ⟨h,by omega,by omega⟩) : j ≤ k)
      have h := not_or.mp (mt mem_union.mpr no)
      simp [pencilCoeff,notMem_support_iff.mp h.1,notMem_support_iff.mp h.2]
  have unit : P.poly.coeff k=1 ∨ P.poly.coeff k= -1 ∨ Q.poly.coeff k=1 ∨ Q.poly.coeff k= -1 := by
    rcases mem_union.mp site with p|q
    · exact (P.units k p).imp_right Or.inl
    · exact Or.inr (Or.inr (Q.units k q))
  obtain ⟨ig,one⟩ := unit_pencil _ _ unit
  let u (y : Torus) := T/(T+(‖A y‖+‖B y‖)^2)
  let C (y : Torus) := twoTerm T ‖A y‖ ‖B y‖
  let K (y : Torus) := ‖pencilCoeff P Q k y‖^2
  have uc : Continuous u := by dsimp [u,A,B,pencilCoeff]; fun_prop (disch := intros; positivity)
  have cm : Continuous C := by dsimp [C,A,B,twoTerm,pencilCoeff]; fun_prop
  have kc : Continuous K := by dsimp [K,pencilCoeff]; fun_prop
  have up (y) : 0<u y := div_pos ht (add_pos_of_pos_of_nonneg ht (sq_nonneg _))
  have cp (y) : 0<C y := by dsimp [C,twoTerm]; positivity
  have a0 := (unit_pencil (P.poly.coeff 0) (Q.poly.coeff 0) (P.constant_unit.imp_right Or.inl)).1.1
  have pt : ∀ᵐ y ∂torusHaar,C y+(u*K) y ≤ pencilMean P Q T y := by
    filter_upwards [a0] with y ha
    let V := facePencil P Q y
    have e0 : V.eval 0=A y := (coeff_zero_eq_eval_zero ..).symm.trans (pencil_coeff ..)
    have en : V.coeff n=B y := pencil_coeff ..
    have active : V.eval 0 ≠ 0 := by rw [e0]; intro z; change 0<‖A y‖^2 at ha; simp [z] at ha
    have edge := mahler_endpoint_remainder V 1 (pencil_degree P Q y) (.one nz) ht (Or.inl active)
    have ex := top_le_mean (rd y)
    rw [rk] at ex
    have sq := pow_le_pow_left₀ (norm_nonneg _) ex 2
    have cont : Continuous (fun x : Torus => T+‖V.eval (fourier 1 x)‖^2) := by fun_prop
    have good := positive_log cont (fun x => add_pos_of_pos_of_nonneg ht (sq_nonneg _))
    change twoTerm T ‖V.eval 0‖ ‖V.coeff n‖+T/(T+(‖V.eval 0‖+‖V.coeff n‖)^2)*(geometricMean torusHaar (fun x => ‖quotientValue (R y) 1 x‖))^2 ≤ _ at edge
    simp only [quotientValue,eval_one,div_one,e0,en] at edge
    rw [show geometricMean torusHaar (fun x => T+‖V.eval (fourier 1 x)‖^2)=pencilMean P Q T y by rw [geometricMean,if_pos good]; rfl] at edge
    exact (add_le_add_right (mul_le_mul_of_nonneg_left sq (up y).le) _).trans edge
  obtain ⟨meanGood,meanEq⟩ := pencil_disintegrate P Q ht
  have kg : finiteLog torusHaar K := ig
  have h := circle_geometricMean_add_le cm.measurable (uc.mul kc).measurable
    (.of_forall fun y => (cp y).le) (.of_forall fun y => mul_nonneg (up y).le (sq_nonneg _)) meanGood pt
  rw [geometricMean_product kg,meanEq] at h
  have m := mul_le_mul_of_nonneg_left (show 1 ≤ geometricMean torusHaar K from one)
    (show 0 ≤ geometricMean torusHaar u by unfold geometricMean; split <;> positivity)
  rw [mul_one] at m
  exact (add_le_add_right m _).trans h

end Littlewood.Diagrams
