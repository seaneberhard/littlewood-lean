module

public import Littlewood.DiagramModelEstimates

@[expose] public section

/-! The two scales of Lemma 4.16 for every wide diagram.
Affine minorants in the squared chord have exact circle means. -/
noncomputable section
open MeasureTheory Real
namespace Littlewood.Diagrams
namespace Auxiliary

private def timeSq (large : Bool) : ℝ := if large then 1 else 1/4
private def p (equal large : Bool) : ℝ := if equal then timeSq large else if large then 1.8 else 0.8
private def q (equal large : Bool) : ℝ := if equal then (if large then 1.375 else 1.2) else 0.8
private def bound (equal large : Bool) : ℝ := if large then (if equal then 3.145 else 3.2) else 1.85

/-- For equal chords the comparison uses a secant in the squared chord.
For a chord and one it uses a tangent to the square root in the two-term formula. -/
private theorem point_lower (e i : Bool) {a : ℝ} (ha : 0 ≤ a^2) (hu : a^2 ≤ 4) :
    p e i+q e i*a^2 ≤ twoTerm (timeSq i) a (if e then a else 1) := by
  let b : ℝ := if e then a else 1
  let T := timeSq i
  let h := 2*(p e i+q e i*a^2)-(T+a^2+b^2)
  have sq : h^2 ≤ (T+(a+b)^2)*(T+(a-b)^2) := by
    cases e <;> cases i <;> dsimp [h,b,T,p,q,timeSq] <;>
      nlinarith only [sq_nonneg (a^2-1.5),mul_nonneg ha (sub_nonneg.mpr hu),ha]
  have sl := le_sqrt_of_sq_le sq
  change _ ≤ (T+a^2+b^2+√((T+(a+b)^2)*(T+(a-b)^2)))/2
  dsimp only [h] at sl; linarith only [sl]

private theorem affine_bound (e i : Bool) :
    bound e i ≤ (p e i+2*q e i+√(p e i*(p e i+4*q e i)))/2 := by
  have sq : (2*bound e i-(p e i+2*q e i))^2 ≤ p e i*(p e i+4*q e i) := by
    cases e <;> cases i <;> norm_num [p,q,timeSq,bound]
  linarith only [le_sqrt_of_sq_le sq]

private theorem signal_lower (e i : Bool) : bound e i ≤ (chordModel e).signal (timeSq i) := by
  let P := p e i
  let Q := q e i
  let f (v : Torus) := P+Q*‖1-fourier 1 v‖^2
  let Y (v : Torus) := twoTerm (timeSq i) ‖1-fourier 1 v‖ ((chordModel e).other v)
  have pp : 0<P := by cases e <;> cases i <;> norm_num [P,p,timeSq]
  have qp : 0 ≤ Q := by cases e <;> cases i <;> norm_num [Q,q]
  have tp : 0<timeSq i := by cases i <;> norm_num [timeSq]
  have fc : Continuous f := by dsimp [f]; fun_prop
  have fp (v : Torus) : 0<f v := add_pos_of_pos_of_nonneg pp (mul_nonneg qp (sq_nonneg _))
  have yc : Continuous Y := by dsimp only [Y,twoTerm]; fun_prop (disch := exact (chordModel e).other_continuous)
  have yp (v : Torus) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have good {g : Torus → ℝ} (c : Continuous g) (pos : ∀ v,0<g v) : finiteLog torusHaar g :=
    ⟨.of_forall pos,(c.log fun v => (pos v).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  have mf : geometricMean torusHaar f=(P+2*Q+√(P*(P+4*Q)))/2 := by
    rw [geometricMean,if_pos (good fc fp),show (∫ v,log (f v) ∂torusHaar)=_ from Quadrature.log_mean_affine_chord pp qp,exp_log (by positivity)]
  have order (v : Torus) : f v ≤ Y v := by
    have h := norm_sub_le (1:ℂ) (fourier 1 v)
    rw [norm_one,norm_character] at h
    have ub : ‖1-fourier 1 v‖^2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
    have b : (chordModel e).other v=if e then ‖1-fourier 1 v‖ else 1 := by cases e <;> rfl
    dsimp only [Y]; rw [b]; exact point_lower e i (sq_nonneg _) ub
  exact (affine_bound e i).trans ((mf.ge.trans (circle_geometricMean_mono (good yc yp) order)))

private theorem equal_remainder : 1/17 ≤ FaceModel.equalChords.remainder 1 := by
  let f (v : Torus) := 1/(1+(‖1-fourier 1 v‖+‖1-fourier 1 v‖)^2)
  have fc : Continuous f := by dsimp [f]; fun_prop (disch := intros; positivity)
  apply le_circle_mean fc (by norm_num)
  intro v
  have h := norm_sub_le (1:ℂ) (fourier 1 v)
  rw [norm_one,norm_character] at h
  have sq := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_le_add h h) 2
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith only [sq]

private theorem complementary (i : Bool) : (if i then (3.2:ℝ) else 1.85) ≤ FaceModel.complementary.signal (timeSq i) := by
  let Y (v : Torus) := twoTerm (timeSq i) ‖1-fourier 1 v‖ ‖1+fourier 1 v‖
  have c : Continuous Y := by dsimp [Y,twoTerm]; fun_prop
  apply le_circle_mean c (by cases i <;> norm_num)
  intro v
  let a := ‖1-fourier 1 v‖
  let b := ‖1+fourier 1 v‖
  have eq : a^2+b^2=4 := complementary_chord_squares _ (norm_character ..)
  have disc (T : ℝ) : T*(T+8) ≤ (T+(a+b)^2)*(T+(a-b)^2) := by
    calc
      _ = T*(T+2*(a^2+b^2)) := by rw [eq]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg (a^2-b^2)]
  change _ ≤ (timeSq i+a^2+b^2+_)/2
  rw [add_assoc (timeSq i),eq]
  cases i
  · change 1.85 ≤ (1/4+4+√((1/4+(a+b)^2)*(1/4+(a-b)^2)))/2
    linarith only [sqrt_nonneg ((1/4+(a+b)^2)*(1/4+(a-b)^2))]
  · have sl : 3 ≤ √((1+(a+b)^2)*(1+(a-b)^2)) := le_sqrt_of_sq_le ((by norm_num : (3:ℝ)^2 ≤ 1*(1+8)).trans (disc 1))
    change 3.2 ≤ (1+4+√((1+(a+b)^2)*(1+(a-b)^2)))/2; linarith only [sl]

end Auxiliary

theorem Diagram.wide_auxiliary_scales (G : Diagram) (wide : G.Wide) :
    1.85 < G.regularizedMahler (1/4) ∧ 3.2 < G.regularizedMahler 1 := by
  obtain ⟨m,_,bounds⟩ := G.wide_model_floors wide
  have base (T : ℝ) (ht : 0<T) : m.signal T < G.regularizedMahler T := by
    let f (v : Torus) := T/(T+(‖1-fourier 1 v‖+m.other v)^2)
    have fp (v : Torus) : 0<f v := div_pos ht (by positivity)
    have fc : Continuous f := by dsimp [f]; fun_prop (disch := intros; positivity)
    have good : finiteLog torusHaar f := ⟨.of_forall fp,(fc.log fun v => (fp v).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
    have gain : 0<m.remainder T := by change 0<geometricMean torusHaar f; rw [geometricMean,if_pos good]; exact exp_pos _
    exact (lt_add_of_pos_right _ gain).trans_le (bounds ht)
  cases m with
  | chordOne => exact ⟨(Auxiliary.signal_lower false false).trans_lt (base _ (by norm_num [Auxiliary.timeSq])),
      (Auxiliary.signal_lower false true).trans_lt (base _ (by norm_num [Auxiliary.timeSq]))⟩
  | equalChords =>
      refine ⟨(Auxiliary.signal_lower true false).trans_lt (base _ (by norm_num [Auxiliary.timeSq])),?_⟩
      have lo : (3.145:ℝ) ≤ FaceModel.equalChords.signal 1 := Auxiliary.signal_lower true true
      have at_one : 3.2 < FaceModel.equalChords.signal 1+FaceModel.equalChords.remainder 1 := by linarith only [lo,Auxiliary.equal_remainder]
      exact at_one.trans_le (bounds zero_lt_one)
  | complementary => exact ⟨(Auxiliary.complementary false).trans_lt (base _ (by norm_num [Auxiliary.timeSq])),(Auxiliary.complementary true).trans_lt (base _ (by norm_num [Auxiliary.timeSq]))⟩

end Littlewood.Diagrams
