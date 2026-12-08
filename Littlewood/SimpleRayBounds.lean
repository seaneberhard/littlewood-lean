module

public import Littlewood.SimpleRayTailWeights
public import Littlewood.DiagramSimpleEstimates

@[expose] public section

/-! Both assertions of Lemma 4.11 and the resulting unconditional diagram gap. -/
noncomputable section
open MeasureTheory Real Finset
namespace Littlewood.Diagrams
open InverseLayer

private theorem cutoff_constants :
    cutTime (2/3) ≤ 0.812 ∧ cutSlope (2/3) ≤ 1.611 ∧ poleCost (π/2) ≤ 3.12 := by
  have upper (x y : ℝ) (xp : 0 < x) (yn : 0 ≤ y) (h : x ≤ ∑ j ∈ range 12,y^j/j.factorial) : log x ≤ y :=
    (log_le_iff_le_exp xp).mpr (h.trans (sum_le_exp_of_nonneg yn 12))
  have l15 : log (3/2) ≤ 0.406 := upper _ _ (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
  have l5 : log 5 ≤ 1.611 := upper _ _ (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
  have l2 : log 2 ≤ 0.694 := upper _ _ (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
  have l3 : log 3 ≤ 1.1 := upper _ _ (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
  have cut {r : ℝ} (rp : 0 < r) (rl : r < 1) : cutTime r=2*log (1/r) ∧ cutSlope r=log ((1+r)/(1-r)) := by
    constructor
    · rw [cutTime,one_div,log_inv]; ring
    · rw [cutSlope,log_div (by positivity) (sub_pos.mpr rl).ne']
  have first := cut (r := 2/3) (by norm_num) (by norm_num)
  have second := cut (r := 1/2) (by norm_num) (by norm_num)
  norm_num at first second
  have cost := poleCost_upper (r := 1/2) (b := π/2) (by norm_num) (by norm_num) (by positivity)
  rw [second.1,second.2] at cost
  refine ⟨?_,?_,?_⟩
  · rw [first.1]; linarith only [l15]
  · rw [first.2]; exact l5
  · linarith only [cost,l2,mul_le_mul_of_nonneg_left l3 (show 0 ≤ π/2 by positivity),pi_lt_d6]

private theorem tail_constant :
    -(1/14:ℝ) < 2*(1-(2/3:ℝ))*(2-6/π)+2.6-
      cutTime (2/3)*(1-2/π)-cutSlope (2/3)*(4/π-1)-(2/π)*poleCost (π/2) := by
  obtain ⟨time,slope,cost⟩ := cutoff_constants
  have one : 0 ≤ 1-2/π := sub_nonneg.mpr ((div_le_one pi_pos).mpr (by linarith only [pi_gt_three]))
  have two : 0 ≤ 4/π-1 := sub_nonneg.mpr ((one_le_div pi_pos).mpr (by linarith only [pi_lt_d6]))
  have b : 1-2/π ≤ 0.364 := by have := (le_div_iff₀ pi_pos).mpr (show 0.636*π ≤ 2 by linarith only [pi_lt_d6]); linarith
  have c : 4/π-1 ≤ 0.274 := by have := (div_le_iff₀ pi_pos).mpr (show 4 ≤ 1.274*π by linarith only [pi_gt_d6]); linarith
  have d : 2/π ≤ 0.637 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d6])
  have e : 0.09 ≤ 2-6/π := by have := (div_le_iff₀ pi_pos).mpr (show 6 ≤ 1.91*π by linarith only [pi_gt_d6]); linarith
  have t := mul_le_mul time b one (by norm_num : (0:ℝ) ≤ 0.812)
  have s := mul_le_mul slope c two (by norm_num : (0:ℝ) ≤ 1.611)
  have p := (mul_le_mul_of_nonneg_left cost (div_nonneg (by norm_num) pi_pos.le)).trans (mul_le_mul_of_nonneg_right d (by norm_num : (0:ℝ) ≤ 3.12))
  linarith only [t,s,p,e]

/-- The high-scale assertion of Lemma 4.11 for all simple rays. -/
theorem Diagram.simple_ray_tail_bound (G : Diagram) (sr : G.SimpleRays) : -(1/14) < G.tail := by
  by_cases ni : G.IsInterval
  · rw [G.interval_tail_zero ni]; norm_num
  obtain ⟨X,neg,off,tail⟩ := G.simple_ray_tail_model sr ni
  rw [tail,(SimpleRay.weighted_parts X).2.2]
  have row := SimpleRay.row_tail X neg off (r := 2/3) (by norm_num) (by norm_num)
  have chord := SimpleRay.chord_tail X off
  linarith only [tail_constant,SimpleRay.mean_cost_lower,SimpleRay.cost_parts.2.2,row,chord]

theorem simpleRayBounds_proved : SimpleRayBounds := by
  refine ⟨fun G sr => (G.simple_ray_tail_bound sr).le,(2*(2-6/π))/π,?_,?_⟩
  · exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ((div_lt_iff₀ pi_pos).mpr (by linarith only [pi_gt_three])))) pi_pos
  · intro G sr ni; exact (div_le_iff₀ pi_pos).mpr ((G.simple_ray_energy_gap sr ni).trans_eq (mul_comm π G.energy))

/-- The uniform form of Proposition 4.9, using the explicit low-scale margin. -/
theorem Diagram.noninterval_energy_gap (G : Diagram) (ni : ¬G.IsInterval) : 31/(42000*π) ≤ G.energy :=
  uniform_gap_of_nonwide_tail (fun H nw _ => (H.simple_ray_tail_bound (Classical.byContradiction fun ns => nw (H.wide_of_not_simple ns))).le) G ni

/-- Proposition 4.9, including the equality case. -/
theorem Diagram.energy_rigidity (G : Diagram) : 0 ≤ G.energy ∧ (G.energy=0 ↔ G.IsInterval) :=
  diagram_energy_rigidity simpleRayBounds_proved wideLowBound_proved wideBisectionBound_proved G

end Littlewood.Diagrams
