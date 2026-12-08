module

public import Littlewood.DiagramFaceRemainder
public import Littlewood.DiagramModelLow

@[expose] public section

/-! The interior-term branch of the wide-diagram band estimate. The
two time samples give a direct proof without an integral over time in (4.12). -/
noncomputable section
open MeasureTheory Real Filter
namespace Littlewood.Diagrams
open Quadrature

def chordModel (equal : Bool) : FaceModel := if equal then .equalChords else .chordOne

private theorem unboosted_model (e i : Bool) :
    let m := chordModel e
    let T := (time i)^2
    let U : ℝ := if i then 3.042 else 1.542
    let z : ℝ := if e then (if i then 1.9344 else 2.62856) else (if i then 1.83972 else 2.55998)
    z+1/(U+(if e then 8 else 5.6)) ≤ (m.signal T+m.remainder T)/T := by
  intro m T U z
  have ht : 0<T := zero_lt_one.trans (time_sq_gt_one i)
  have tu : T ≤ U := time_sq_upper i
  have ut : U ≤ 3.042 := by cases i <;> norm_num [U]
  let a (v : Torus) := ‖1-fourier 1 v‖
  let b (v : Torus) := m.other v
  have ac : Continuous a := (continuous_const.sub (fourier 1).continuous).norm
  have bc : Continuous b := m.other_continuous
  have shape (v) : b v=if e then a v else 1 := by cases e <;> rfl
  let Y (v : Torus) := twoTerm T (a v) (b v)
  have yc : Continuous Y := by dsimp [Y,twoTerm]; fun_prop
  have yp (v) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have eq (v) : yValue e false T (a v^2)=Y v := by
    have av : 0 ≤ a v := norm_nonneg _
    have bv : √(secondSq e (a v^2))=b v := by rw [shape]; cases e <;> simp [secondSq,sqrt_sq av]
    rw [yValue_eq_twoTerm _ _ _ (sq_nonneg _),sqrt_sq av,bv,show correction e false=0 by rfl,zero_div,sub_zero,mul_one]
  have raw := geometric_mean_quadrature e false i
  change zeta e false T ≤ exp (∫ v,log (yValue e false T (a v^2)) ∂torusHaar)/T at raw
  simp_rw [eq] at raw
  have ym := circle_mean_after_rotation id (MeasurePreserving.id torusHaar) yc yp
  have ylower : z ≤ m.signal T/T := (unboosted_zeta_lower e i).trans (by
    change _ ≤ geometricMean torusHaar Y/T; rw [show geometricMean torusHaar Y=_ from ym]; exact raw)
  let D (v : Torus) := T+(a v+b v)^2
  let p := if e then T else T+2
  let q : ℝ := if e then 4 else 2
  let E (v : Torus) := p+q*(a v)^2
  let L := (p+2*q+sqrt (p*(p+4*q)))/2
  have pp : 0<p := by cases e <;> simp [p,ht] <;> linarith only [ht]
  have qp : 0 ≤ q := by cases e <;> norm_num [q]
  have lp : 0<L := by dsimp only [L]; positivity
  have ec : Continuous E := by dsimp only [E]; fun_prop
  have ep (v) : 0<E v := add_pos_of_pos_of_nonneg pp (mul_nonneg qp (sq_nonneg _))
  have eg : finiteLog torusHaar E := ⟨.of_forall ep,(ec.log fun v => (ep v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩
  have me : geometricMean torusHaar E=L := by
    rw [geometricMean,if_pos eg,show (∫ v,log (E v) ∂torusHaar)=log L from log_mean_affine_chord pp qp,exp_log lp]
  have order (v) : D v ≤ E v := by
    dsimp only [D,E]; rw [shape]; cases e <;> dsimp [p,q] <;> nlinarith only [sq_nonneg (a v-1)]
  have mD : geometricMean torusHaar D ≤ L := (circle_geometricMean_mono eg order).trans me.le
  have lc : L ≤ U+(if e then 8 else 5.6) := by
    cases e
    · have sq : (T+2)*(T+2+4*2) ≤ (T+5.2)^2 := by nlinarith only [tu,ut]
      have h := sqrt_le_sqrt sq; rw [sqrt_sq (by linarith only [ht])] at h
      dsimp [L,p,q]; linarith only [h,tu]
    · have sq : T*(T+4*4) ≤ (T+8)^2 := by nlinarith
      have h := sqrt_le_sqrt sq; rw [sqrt_sq (by linarith only [ht])] at h
      change (T+2*4+√(T*(T+4*4)))/2 ≤ U+8
      calc
        _ ≤ (T+2*4+(T+8))/2 := div_le_div_of_nonneg_right (add_le_add_right h _) (by norm_num)
        _ ≤ U+8 := by linarith only [tu]
  have dc : Continuous D := by dsimp only [D]; fun_prop
  have dp (v) : 0<D v := by dsimp [D]; positivity
  have dg : finiteLog torusHaar D := ⟨.of_forall dp,(dc.log fun v => (dp v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩
  have md : 0<geometricMean torusHaar D := by rw [geometricMean,if_pos dg]; exact exp_pos _
  have r : m.remainder T=T/geometricMean torusHaar D := ratio_circle_mean dc dp ht
  rw [add_div,r,div_right_comm T,div_self ht.ne']
  exact add_le_add ylower (div_le_div_of_nonneg_left zero_le_one md (mD.trans lc))

/-- For either of the two noncomplementary models, an interior term
suffices for the required threshold independently of the auxiliary diagram. -/
theorem FaceComparison.interior_band {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    (e : Bool) (model : ∀ {T : ℝ},0<T → (chordModel e).signal T+(chordModel e).remainder T ≤
      geometricMean torusHaar (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖)) :
    (if e then (2.408:ℝ) else 2.395) < exp G.band := by
  let c (i : Bool) : ℝ := if e then (if i then 2.11 else 2.83) else (if i then 2.047 else 2.81)
  let r (i : Bool) : ℝ := if e then (if i then 1.46 else 1.69) else (if i then 1.44 else 1.68)
  have scale (i : Bool) : c i ≤ exp (G.logLayer (time i)) := by
    have tp : 0<time i := by cases i <;> dsimp [time] <;> positivity
    have ht := sq_pos_of_pos tp
    have lower := (unboosted_model e i).trans (div_le_div_of_nonneg_right (model ht) ht.le)
    apply comp.improve_at_scale tp (time_sq_upper i) (r := r i) _ _ lower
    all_goals cases e <;> cases i <;> norm_num [c,r]
  have prod := mul_le_mul (scale false) (scale true) (show 0 ≤ c true by cases e <;> norm_num [c]) (exp_pos _).le
  have margin : (if e then (2.408:ℝ) else 2.395) < sqrt (c false*c true) := by
    apply lt_sqrt_of_sq_lt; cases e <;> norm_num [c]
  exact (margin.trans_le (sqrt_le_sqrt prod)).trans_le G.band_two_scales

end Littlewood.Diagrams
