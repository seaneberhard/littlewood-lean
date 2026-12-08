module

public import Littlewood.DiagramFacePolynomial
public import Littlewood.MahlerEndpoints

@[expose] public section

/-! Laurent coordinates on an exposed edge of the Newton polygon in Proposition 4.13. -/
noncomputable section
open Finset MeasureTheory Polynomial UnitAddTorus
open scoped Classical ComplexConjugate
namespace Littlewood.Diagrams

/-- The first variable runs along the edge and the second runs in its normal direction. -/
def edgeCoords (p q r s : ℤ) : Torus × Torus →+ UnitAddTorus Bool where
  toFun a i := if i then q • a.2 + s • a.1 else p • a.2 + r • a.1
  map_zero' := by ext i; cases i <;> simp
  map_add' a b := by ext i; cases i <;> simp <;> abel

theorem edgeCoords_preserves {p q r s : ℤ} (det : p*s-q*r=1) :
    MeasurePreserving (edgeCoords p q r s) (torusHaar.prod torusHaar) (productHaar Bool) := by
  apply AddMonoidHom.measurePreserving
  · apply continuous_pi; intro i; cases i <;> dsimp [edgeCoords] <;> fun_prop
  · intro z
    refine ⟨(p • z true-q • z false,s • z false-r • z true),?_⟩
    funext i; cases i <;> dsimp [edgeCoords] <;> simp only [smul_sub,smul_smul]
    · calc
        _ = (p*s-q*r) • z false := by simp only [sub_smul]; rw [mul_comm r p,mul_comm r q]; abel
        _ = z false := by rw [det,one_smul]
    · calc
        _ = (p*s-q*r) • z true := by simp only [sub_smul]; rw [mul_comm s q,mul_comm s p]; abel
        _ = z true := by rw [det,one_smul]
  · simp

private theorem char_linear (k p r : ℤ) (x v : Torus) :
    fourier k (p • x + r • v) = fourier (p*k) x * fourier (r*k) v := by
  simp only [fourier_apply,smul_add,smul_smul,AddCircle.toCircle_add,Circle.coe_mul]
  rw [mul_comm k p,mul_comm k r]

theorem faceWave_edgeCoords (p q r s : ℤ) (a : ℤ×ℤ) (v x : Torus) :
    faceWave a (edgeCoords p q r s (v,x)) =
      fourier (level p q a.1 a.2) x * fourier (level r s a.1 a.2) v := by
  simp only [faceWave,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool,exponent,edgeCoords,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Bool.false_eq_true,if_false,if_true,level,fourier_add,char_linear]
  ring

/-- The Laurent polynomial on the supporting line of height `h`. -/
def Diagram.edgeFace (G : Diagram) (p q r s h : ℤ) (v : Torus) : ℂ :=
  ∑ a ∈ G.jumps, (faceCoeff G p q h a : ℂ)*fourier (level r s a.1 a.2) v

theorem Diagram.facePolynomial_edgeCoords (G : Diagram) (p q r s h : ℤ) (v x : Torus) :
    G.facePolynomial p q h (edgeCoords p q r s (v,x)) =
      fourier h x * G.edgeFace p q r s h v := by
  unfold Diagram.facePolynomial Diagram.edgeFace
  rw [mul_sum]; apply sum_congr rfl; intro a _
  rw [faceWave_edgeCoords]; by_cases e : level p q a.1 a.2=h
  · rw [e]; ring
  · simp [faceCoeff,e]

/-- Removing the lowest normal power leaves an ordinary polynomial in the normal variable. -/
def Diagram.edgePolynomial (G : Diagram) (p q r s lo : ℤ) (v : Torus) : ℂ[X] :=
  ∑ a ∈ G.jumps, Polynomial.monomial (level p q a.1 a.2-lo).toNat
    ((faceJump G a : ℂ)*fourier (level r s a.1 a.2) v)

theorem Diagram.edgePolynomial_coeff (G : Diagram) {p q : ℤ} (r s : ℤ) {lo h : ℤ} (v : Torus)
    (lower : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2) (lh : lo ≤ h) :
    (G.edgePolynomial p q r s lo v).coeff (h-lo).toNat = G.edgeFace p q r s h v := by
  unfold Diagram.edgePolynomial Diagram.edgeFace
  rw [finsetSum_coeff]; apply sum_congr rfl; intro a ha
  have l := lower a ha
  have eq : (level p q a.1 a.2-lo).toNat=(h-lo).toNat ↔ level p q a.1 a.2=h := by omega
  by_cases e : level p q a.1 a.2=h <;> simp [coeff_monomial,faceCoeff,e,eq]

theorem Diagram.edgePolynomial_degree (G : Diagram) {p q : ℤ} (r s lo : ℤ) {hi : ℤ} (v : Torus)
    (upper : ∀ a ∈ G.jumps, level p q a.1 a.2 ≤ hi) :
    (G.edgePolynomial p q r s lo v).natDegree ≤ (hi-lo).toNat := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  exact (natDegree_monomial_le _).trans (Int.toNat_le_toNat (sub_le_sub_right (upper a ha) lo))

theorem Diagram.edgePolynomial_eval (G : Diagram) {p q : ℤ} (r s : ℤ) {lo : ℤ} (v x : Torus)
    (lower : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2)
    (regular : 1-fourier 1 (edgeCoords p q r s (v,x) false) ≠ 0) :
    fourier lo x * (G.edgePolynomial p q r s lo v).eval (fourier 1 x) =
      (1-fourier 1 (edgeCoords p q r s (v,x) false))*G.eval (edgeCoords p q r s (v,x)) := by
  rw [← G.jump_sum _ regular]
  unfold Diagram.edgePolynomial
  rw [eval_finsetSum,mul_sum]; apply sum_congr rfl; intro a ha
  have l := lower a ha
  rw [eval_monomial,← character_nat,Int.toNat_of_nonneg (sub_nonneg.mpr l),faceWave_edgeCoords]
  have e : fourier lo x * fourier (level p q a.1 a.2-lo) x=fourier (level p q a.1 a.2) x := by
    rw [← fourier_add]; congr 2; omega
  rw [← e]; ring

/-- The sole pole of the diagram comes from this binomial on each normal circle. -/
def edgeDenominator (p r : ℤ) (v : Torus) : ℂ[X] :=
  1-C (fourier r v)*X^p.toNat

private theorem denominator_eval {p : ℤ} (hp : 0<p) (q r s : ℤ) (v x : Torus) :
    (edgeDenominator p r v).eval (fourier 1 x)=1-fourier 1 (edgeCoords p q r s (v,x) false) := by
  change _ = 1-fourier 1 (p • x + r • v)
  rw [char_linear]; simp only [edgeDenominator,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,mul_one]
  rw [← character_nat,Int.toNat_of_nonneg hp.le,mul_comm (fourier r v)]

private theorem denominator_admissible {p lo hi : ℤ} (hp : 0<p) (width : p<hi-lo) (r : ℤ) (v : Torus) :
    EndpointDenominator (hi-lo).toNat (edgeDenominator p r v) :=
  .binomial _ (norm_character ..) _ (by omega) (by omega)

private theorem endpoints (G : Diagram) {p q lo hi : ℤ} (r s : ℤ) (v : Torus)
    (lower : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2) (lh : lo ≤ hi) :
    (G.edgePolynomial p q r s lo v).eval 0=G.edgeFace p q r s lo v ∧
      (G.edgePolynomial p q r s lo v).coeff (hi-lo).toNat=G.edgeFace p q r s hi v := by
  constructor
  · simpa only [sub_self,Int.toNat_zero,coeff_zero_eq_eval_zero] using
      G.edgePolynomial_coeff r s v lower (le_refl lo)
  · exact G.edgePolynomial_coeff r s v lower lh

/-- On every regular fibre the two quotients of Proposition 2.32 are the
original diagram and the transferred diagram, up to the same character. -/
theorem Diagram.edge_quotients (G : Diagram) {p q r s lo hi : ℤ} (hp : 0<p) (width : p<hi-lo)
    (bounds : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2 ∧ level p q a.1 a.2 ≤ hi) (v x : Torus)
    (regular : (edgeDenominator p r v).eval (fourier 1 x) ≠ 0) :
    let V := G.edgePolynomial p q r s lo v
    let W := edgeDenominator p r v
    let z := edgeCoords p q r s (v,x)
    fourier lo x*quotientValue V W x=G.eval z ∧
      fourier lo x*quotientValue (V-endpointPart (hi-lo).toNat V W) W x=(G.edgeTransfer p q lo hi).eval z := by
  intro V W z
  let n := (hi-lo).toNat
  have lh : lo ≤ hi := by omega
  have den : W.eval (fourier 1 x)=1-fourier 1 (z false) := denominator_eval hp q r s v x
  have nz : W.eval (fourier 1 x) ≠ 0 := regular
  have ve : fourier lo x*V.eval (fourier 1 x)=W.eval (fourier 1 x)*G.eval z := by
    rw [den]; exact G.edgePolynomial_eval r s v x (fun a ha => (bounds a ha).1) (den ▸ nz)
  have ends := endpoints G r s v (fun a ha => (bounds a ha).1) lh
  have phase : fourier lo x*fourier 1 x^n=fourier hi x := by
    rw [← character_nat,Int.toNat_of_nonneg (sub_nonneg.mpr lh),← fourier_add]; congr 2; omega
  have zw : conj (W.eval (fourier 1 x)) = -(fourier (-1) (z false))*W.eval (fourier 1 x) := by
    have unit : fourier (-1) (z false)*fourier 1 (z false)=1 := by rw [← fourier_add]; exact fourier_zero
    rw [den,map_sub,map_one,← fourier_neg]; linear_combination -unit
  have deg : W.natDegree ≤ n := by
    apply (natDegree_sub_le ..).trans
    exact max_le (by simp) ((natDegree_C_mul_X_pow_le ..).trans (by dsimp [n]; omega))
  constructor
  · rw [quotientValue,← mul_div_assoc,div_eq_iff nz,ve,mul_comm]
  · rw [quotientValue,← mul_div_assoc,div_eq_iff nz,eval_sub,endpointPart,eval_add,eval_mul,eval_mul,
      eval_C,eval_C,conjugateReflect_eval deg (norm_character ..),zw,
      G.edgeTransfer_eval width,G.facePolynomial_edgeCoords,G.facePolynomial_edgeCoords]
    change _ = (G.eval z-fourier lo x*G.edgeFace p q r s lo v+
      fourier (-1) (z false)*(fourier hi x*G.edgeFace p q r s hi v))*W.eval (fourier 1 x)
    rw [← ends.1,← ends.2]
    change _ = (G.eval z-fourier lo x*V.eval 0+fourier (-1) (z false)*(fourier hi x*V.coeff n))*W.eval (fourier 1 x)
    linear_combination ve + V.coeff n*fourier (-1) (z false)*W.eval (fourier 1 x)*phase

/-- Proposition 4.13(a) before taking the geometric mean in the tangential variable. -/
theorem Diagram.edge_fibre_estimate (G : Diagram) {p q r s lo hi : ℤ} (hp : 0<p) (width : p<hi-lo)
    (bounds : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2 ∧ level p q a.1 a.2 ≤ hi) (v : Torus)
    {T S u : ℝ} (hs : 0 ≤ S) (hu : 0 ≤ u) (ul : u<1) (hr : 0<T-u*S)
    (budget : u*(T-u*S+(‖G.edgeFace p q r s lo v‖+‖G.edgeFace p q r s hi v‖)^2) ≤ T-u*S) :
    twoTerm (T-u*S) ‖G.edgeFace p q r s lo v‖ ‖G.edgeFace p q r s hi v‖+
      u*geometricMean torusHaar (fun x => S+‖(G.edgeTransfer p q lo hi).eval (edgeCoords p q r s (v,x))‖^2) ≤
      geometricMean torusHaar (fun x => T+‖G.eval (edgeCoords p q r s (v,x))‖^2) := by
  let V := G.edgePolynomial p q r s lo v
  let W := edgeDenominator p r v
  let n := (hi-lo).toNat
  have ends := endpoints G r s v (fun a ha => (bounds a ha).1) (show lo ≤ hi by omega)
  have denNZ : W ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval 0) h
    simp [W,edgeDenominator,zero_pow (show p.toNat ≠ 0 by omega)] at e
  have reg := (polynomial_log_mean W denNZ).1
  have original : (fun x => T+‖quotientValue V W x‖^2) =ᵐ[torusHaar] fun x => T+‖G.eval (edgeCoords p q r s (v,x))‖^2 := by
    filter_upwards [reg] with x hx
    have e := congrArg norm (G.edge_quotients (s := s) hp width bounds v x hx).1
    simpa only [norm_mul,norm_character,one_mul] using congrArg (fun a : ℝ => T+a^2) e
  have transfer : (fun x => S+‖quotientValue (V-endpointPart n V W) W x‖^2) =ᵐ[torusHaar]
      fun x => S+‖(G.edgeTransfer p q lo hi).eval (edgeCoords p q r s (v,x))‖^2 := by
    filter_upwards [reg] with x hx
    have e := congrArg norm (G.edge_quotients (s := s) hp width bounds v x hx).2
    simpa only [norm_mul,norm_character,one_mul] using congrArg (fun a : ℝ => S+a^2) e
  have est := mahler_endpoint_estimate V W (G.edgePolynomial_degree r s lo v fun a ha => (bounds a ha).2)
    (denominator_admissible hp width r v) hs hu ul hr (by simpa only [V,ends.1,ends.2] using budget)
  rw [geometricMean_congr original,geometricMean_congr transfer] at est
  simpa only [V,ends.1,ends.2] using est

end Littlewood.Diagrams
