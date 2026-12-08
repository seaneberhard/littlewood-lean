module

public import Littlewood.DiagramMixedFaces
public import Littlewood.MahlerQuadrature

@[expose] public section

/-! Equation (4.10) and the boosted direct cases of Lemma 4.15. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Classical
namespace Littlewood.Diagrams
open Quadrature

theorem twoTerm_swap (T a b : ℝ) : twoTerm T a b=twoTerm T b a := by
  rw [twoTerm_root,twoTerm_root,add_right_comm T,mul_comm a b]

private theorem weight_admissible {T D S K : ℝ} (ht : 0<T) (hs : 0<S) (hk : 0 ≤ K)
    (budget : T+S+K ≤ D) :
    0 ≤ T/D ∧ T/D<1 ∧ 0<T-T/D*S ∧ T/D*(T-T/D*S+K) ≤ T-T/D*S := by
  have dp : 0<D := by linarith only [budget,ht,hs,hk]
  have ds : S<D := by linarith only [budget,ht,hk]
  have r : 0<T-T/D*S := by
    rw [show T-T/D*S=T*(D-S)/D by field_simp]; exact div_pos (mul_pos ht (sub_pos.mpr ds)) dp
  refine ⟨(div_pos ht dp).le,(div_lt_one dp).mpr (by linarith only [budget,hs,hk]),r,?_⟩
  field_simp [dp.ne']; nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr budget),mul_nonneg ht.le hs.le]

theorem circle_mean_after_rotation (τ : Torus → Torus) (mp : MeasurePreserving τ torusHaar torusHaar)
    {f : Torus → ℝ} (ct : Continuous f) (pos : ∀ x,0<f x) :
    geometricMean torusHaar (fun v => f (τ v))=exp (∫ v,log (f v) ∂torusHaar) := by
  have it := (ct.log fun v => (pos v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have good : finiteLog torusHaar (fun v => f (τ v)) := ⟨.of_forall fun v => pos _,(mp.integrable_comp it.aestronglyMeasurable).mpr it⟩
  rw [geometricMean,if_pos good,integral_pullback (g := fun v => log (f v)) mp it.aestronglyMeasurable]

/-- At each positive squared scale above one, retain the auxiliary diagram
with its full coefficient `1/d` from (4.10). -/
theorem FaceComparison.chord_signal {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    {e : Bool} (law : ChordFaces P Q e) {T : ℝ} (gt : 1<T) :
    exp (∫ v : Torus, log (yValue e true T (‖1-fourier 1 v‖^2)) ∂torusHaar)/T+
      H.regularizedMahler (correction e true)/dMean e T ≤ G.regularizedMahler T/T := by
  obtain ⟨τ,mp,ord⟩ := law
  let a (v : Torus) := ‖1-fourier 1 v‖
  let b (v : Torus) := if e then a v else 1
  let S := correction e true
  let D (v : Torus) := Dvalue e T (a v^2)
  let u (v : Torus) := T/D v
  let y (v : Torus) := yValue e true T (a v^2)
  have ac : Continuous a := (continuous_const.sub (fourier 1).continuous).norm
  have dc : Continuous D := by dsimp [D,Dvalue]; fun_prop
  have ht : 0<T := zero_lt_one.trans gt
  have hs : 0<S := by cases e <;> norm_num [S,correction]
  have budget (v) : T+S+(a v+b v)^2 ≤ D v := by
    cases e <;> dsimp [S,D,Dvalue,offset,Quadrature.slope,correction,b] <;> nlinarith only [sq_nonneg (a v-3/2)]
  have dp (v) : 0<D v := by linarith only [budget v,sq_nonneg (a v+b v),hs,ht]
  have uc : Continuous u := continuous_const.div dc fun v => (dp v).ne'
  have up (v) : 0<u v := div_pos ht (dp v)
  have ww (v) := weight_admissible ht hs (sq_nonneg (a v+b v)) (budget v)
  have yy (v) : y v=twoTerm (T-u v*S) (a v) (b v) := by
    rw [show y v=yValue e true T (a v^2) by rfl,yValue_eq_twoTerm e true T (sq_nonneg _)]
    have abase : 0 ≤ a v := norm_nonneg _
    have second : √(secondSq e (a v^2))=b v := by cases e <;> simp [b,secondSq,sqrt_sq abase]
    rw [second,sqrt_sq abase]; congr 1; dsimp [u,D,S]; ring
  have yc : Continuous y := by
    have bc : Continuous b := by cases e <;> simp [b,ac,continuous_const]
    rw [show y=(fun v => twoTerm (T-u v*S) (a v) (b v)) by funext v; exact yy v]
    unfold twoTerm; fun_prop
  have yp (v) : 0<y v := by rw [yy]; have h := (ww v).2.2.1; dsimp [twoTerm]; positivity
  have ru := circle_mean_after_rotation τ mp uc up
  have ry := circle_mean_after_rotation τ mp yc yp
  have ui := (dc.log fun v => (dp v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have dm : 0<dMean e T := by cases e <;> dsimp [dMean,offset,Quadrature.slope] <;> positivity
  have eu : geometricMean torusHaar (fun v => u (τ v))=T/dMean e T := by
    rw [ru]; simp_rw [show ∀ v,log (u v)=log T-log (D v) from fun v => log_div ht.ne' (dp v).ne']
    rw [integral_sub (integrable_const _) ui,integral_const,probReal_univ,one_smul,exp_sub,exp_log ht,
      show (∫ v,log (D v) ∂torusHaar)=log (dMean e T) from log_mean_denominator e gt,exp_log dm]
  have weight : ∀ᵐ v ∂torusHaar, 0 ≤ u (τ v) ∧ u (τ v)<1 ∧ 0<T-u (τ v)*S ∧
      u (τ v)*(T-u (τ v)*S+(‖P.value v‖+‖Q.value v‖)^2) ≤ T-u (τ v)*S := by
    apply Eventually.of_forall; intro v
    have z := ord v
    change (‖P.value v‖=a (τ v) ∧ ‖Q.value v‖=b (τ v)) ∨ (‖Q.value v‖=a (τ v) ∧ ‖P.value v‖=b (τ v)) at z
    rcases z with ⟨p,q⟩|⟨q,p⟩
    · rw [p,q]; exact ww (τ v)
    · rw [p,q,add_comm (b (τ v)) (a (τ v))]; exact ww (τ v)
  have eq (v) : twoTerm (T-u (τ v)*S) ‖P.value v‖ ‖Q.value v‖=y (τ v) := by
    rw [yy]; rcases ord v with ⟨p,q⟩|⟨q,p⟩
    · rw [p,q]
    · rw [q,p]; apply twoTerm_swap
  have h := comp ht hs.le (fun v => u (τ v)) (uc.measurable.comp mp.measurable) weight
  simp_rw [eq] at h; rw [ry,eu] at h
  apply (le_div_iff₀ ht).mpr
  calc
    _ = exp (∫ v, log (y v) ∂torusHaar)+(T/dMean e T)*H.regularizedMahler S := by
      dsimp only [y,a,S]; field_simp
    _ ≤ G.regularizedMahler T := h

/-- Both rational quadrature margins now apply directly to actual diagram
faces whenever the auxiliary diagram has the stated single-scale lower bound. -/
theorem FaceComparison.chord_band {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    {e : Bool} (law : ChordFaces P Q e) (boost : extra e ≤ H.regularizedMahler (correction e true)) :
    (if e then (2.408:ℝ) else 2.395) < exp G.band := by
  apply G.band_of_two_certificates e
  intro i
  let T := (time i)^2
  have ht : 0<time i := by cases i <;> dsimp [time] <;> positivity
  have tpos : 0<T := sq_pos_of_pos ht
  have dp : 0<dMean e T := by cases e <;> dsimp [dMean,offset,Quadrature.slope] <;> positivity
  have h := comp.chord_signal law (time_sq_gt_one i)
  rw [G.regularizedMahler_sq ht,mul_div_cancel_left₀ _ tpos.ne'] at h
  exact (add_le_add (geometric_mean_quadrature e true i) (div_le_div_of_nonneg_right boost dp.le)).trans h

end Littlewood.Diagrams
