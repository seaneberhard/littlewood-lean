module

public import Littlewood.QuadratureFormula
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! All four finite geometric-mean comparisons following equation (4.11).
Each table entry is an inward rational lower bound for a larger quadratic
root. Lean verifies the root inequalities, eight-factor products and the
normalizing denominators by exact arithmetic. -/
noncomputable section
open Real Finset
namespace Littlewood.Diagrams.Quadrature

private def TL (later : Bool) : ℝ :=
  (if later then 3.0416094 else 1.5415534)

private def TU (later : Bool) : ℝ :=
  (if later then 3.0416095 else 1.5415535)

private theorem scale_bounds (later : Bool) : TL later ≤ (time later)^2 ∧ (time later)^2 ≤ TU later := by
  cases later
  · have hp : 0 < 8*exp 1 := by positivity
    have lo : 1.2415931129 ≤ 27/(8*exp 1) := (le_div_iff₀ hp).mpr (by linarith only [exp_one_lt_d9])
    have hi : 27/(8*exp 1) ≤ 1.241593115 := (div_le_iff₀ hp).mpr (by linarith only [exp_one_gt_d9])
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.2415931129) lo 2
    have hu := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 27/(8*exp 1)) hi 2
    dsimp [TL,TU,time]; constructor <;> linarith only [hl,hu]
  · have hp : 0 < 27*exp 1 := by positivity
    have lo : 1.7440210534 ≤ 128/(27*exp 1) := (le_div_iff₀ hp).mpr (by linarith only [exp_one_lt_d9])
    have hi : 128/(27*exp 1) ≤ 1.7440210555 := (div_le_iff₀ hp).mpr (by linarith only [exp_one_gt_d9])
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.7440210534) lo 2
    have hu := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 128/(27*exp 1)) hi 2
    dsimp [TL,TU,time]; constructor <;> linarith only [hl,hu]

theorem time_sq_gt_one (later : Bool) : 1<(time later)^2 := by
  apply lt_of_lt_of_le _ (scale_bounds later).1
  cases later <;> norm_num [TL]

theorem time_sq_upper (later : Bool) : (time later)^2 ≤ if later then 3.042 else 1.542 :=
  (scale_bounds later).2.trans (by cases later <;> norm_num [TU])

private def dUpper (equal : Bool) (later : Bool) : ℝ :=
  (if equal then (if later then 9.630164 else 7.718653) else (if later then 9.585143 else 8.028916))

private def entry (equal : Bool) (boost : Bool) (later : Bool) : Fin 8 → ℝ :=
  match equal, boost, later with
  | true, true, true => ![9.98195, 16.33022, 31.04458, 55.76669, 89.1894, 125.9943, 157.91092, 176.51789]
  | true, true, false => ![2.76082, 6.39624, 15.94614, 33.57384, 58.87787, 87.7987, 113.44682, 128.58025]
  | true, false, true => ![10.74248, 17.09734, 31.83459, 56.59121, 90.05104, 126.8888, 158.82955, 177.4492]
  | true, false, false => ![3.14645, 6.79183, 16.36804, 34.02921, 59.36609, 88.3146, 113.98249, 129.12617]
  | false, true, true => ![23.83937, 27.44194, 34.87514, 46.12059, 60.26048, 75.14391, 87.71522, 94.94512]
  | false, true, false => ![11.54401, 13.82261, 18.82601, 26.96359, 37.8205, 49.7234, 60.03612, 66.04957]
  | false, false, true => ![26.88895, 30.54654, 38.05379, 49.35696, 63.5281, 78.42363, 90.99775, 98.22763]
  | false, false, false => ![13.09585, 15.44456, 20.53473, 28.72341, 39.59244, 51.48939, 61.79322, 67.80122]

private def rootLower (equal : Bool) (boost : Bool) (later : Bool) : ℝ :=
  (if equal then (if boost then (if later then 55.37377 else 30.31295) else (if later then 56.68261 else 31.28851)) else (if boost then (if later then 50.09845 else 29.69146) else (if later then 53.6562 else 31.69697)))

private def lower (equal : Bool) (boost : Bool) (later : Bool) : ℝ :=
  (if equal then (if boost then (if later then 2.08184 else 2.78629) else (if later then 1.9344 else 2.62856)) else (if boost then (if later then 2.05158 else 2.79656) else (if later then 1.83972 else 2.55998)))


set_option maxHeartbeats 4000000 in
private theorem entry_bounds (e b l : Bool) (j : Fin 8) :
    0 ≤ entry e b l j ∧ entry e b l j ≤ nodeValue e b ((time l)^2) (chordNodeSq j) := by
  have pos : 0 ≤ entry e b l j := by
    cases e <;> cases b <;> cases l <;> fin_cases j <;> norm_num [entry]
  refine ⟨pos,node_cert e b (scale_bounds l) (chord_node_bounds j) ?_ ?_ pos ?_⟩
  · cases l <;> norm_num [TL]
  · fin_cases j <;> norm_num [nodeLo]
  · cases e <;> cases b <;> cases l <;> fin_cases j <;>
      norm_num [entry,TL,TU,offset,slope,secondSq,correction,nodeLo,nodeHi]

private theorem lower_bound (e b l : Bool) : lower e b l ≤ correctedZeta e b l := by
  let T := (time l)^2
  have tr := scale_bounds l
  have dpos : 0<dMean e T := by
    have o : 0<offset e := by cases e <;> norm_num [offset]
    have q : 0<slope e := by cases e <;> norm_num [slope]
    dsimp only [dMean,T]; positivity
  have du : dMean e T ≤ dUpper e l := by
    apply mean_upper ⟨sq_nonneg _,tr.2⟩
    all_goals cases e <;> cases l <;> norm_num [offset,slope,TU,dUpper]
  have tv : 0 < T := by
    have h : 0 < TL l := by cases l <;> norm_num [TL]
    exact h.trans_le tr.1
  have rt : 0 ≤ rootLower e b l := by cases e <;> cases b <;> cases l <;> norm_num [rootLower]
  have prod : (rootLower e b l)^8 ≤ ∏ j : Fin 8,entry e b l j := by
    cases e <;> cases b <;> cases l <;> norm_num [rootLower,entry,Fin.prod_univ_succ]
  have rh := root8_lower (prod.trans (Finset.prod_le_prod₀ (fun i _ => (entry_bounds e b l i).1)
    (fun i _ => (entry_bounds e b l i).2)))
  have frac : rootLower e b l/(TU l*dUpper e l*1.000381) ≤ zeta e b T := by
    apply div_le_div₀ (rt.trans rh) rh (mul_pos (mul_pos tv dpos) inflation_bound.1)
    have tU : 0 ≤ TU l := tv.le.trans tr.2
    have dU : 0 ≤ dUpper e l := dpos.le.trans du
    exact mul_le_mul (mul_le_mul tr.2 du dpos.le tU) inflation_bound.2 inflation_bound.1.le (mul_nonneg tU dU)
  have term : (if b then extra e/dUpper e l else 0) ≤ (if b then extra e/dMean e T else 0) := by
    cases b
    · exact le_refl _
    · apply div_le_div_of_nonneg_left _ dpos du
      cases e <;> norm_num [extra]
  apply le_trans _ (add_le_add frac term)
  cases e <;> cases b <;> cases l <;> norm_num [lower,rootLower,TU,dUpper,extra]

theorem correctedZeta_nonneg (e b i : Bool) : 0 ≤ correctedZeta e b i :=
  (show 0 ≤ lower e b i by cases e <;> cases b <;> cases i <;> norm_num [lower]).trans (lower_bound e b i)

theorem unboosted_zeta_lower (e i : Bool) :
    (if e then (if i then (1.9344:ℝ) else 2.62856) else (if i then 1.83972 else 2.55998)) ≤ zeta e false ((time i)^2) := by
  simpa only [lower,correctedZeta,ite_false,zero_div,add_zero,Bool.false_eq_true,ite_false] using lower_bound e false i

/-- The four geometric means on the two halves of [1,2] exceed the
paper's strict decimal thresholds, for b′=ℓ and b′=1 respectively. -/
theorem eight_node_margins (equal boost : Bool) :
    (if equal then (if boost then 2.408 else 2.25) else (if boost then 2.395 else 2.17)) <
      sqrt (correctedZeta equal boost false*correctedZeta equal boost true) := by
  let v := lower equal boost false
  let w := lower equal boost true
  have pv : 0 ≤ v := by cases equal <;> cases boost <;> norm_num [v,lower]
  have pw : 0 ≤ w := by cases equal <;> cases boost <;> norm_num [w,lower]
  apply Real.lt_sqrt_of_sq_lt
  apply lt_of_lt_of_le _ (mul_le_mul (lower_bound equal boost false) (lower_bound equal boost true)
    pw (pv.trans (lower_bound equal boost false)))
  cases equal <;> cases boost <;> norm_num [lower]

end Littlewood.Diagrams.Quadrature
