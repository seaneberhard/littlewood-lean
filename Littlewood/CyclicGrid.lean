module

public import Littlewood.Doubling
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! Equal Haar cells indexed by Z/qZ, their additive carries, and their mesh. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

def circleCoord (x : Torus) : ℝ := (AddCircle.measurableEquivIco (1:ℝ) 0 x).val

theorem coe_circleCoord (x : Torus) : (circleCoord x : Torus) = x :=
  (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply x

def gridIndex (q : ℕ) (x : Torus) : ZMod q := (⌊(q:ℝ)*circleCoord x⌋ : ℤ)

variable (q : ℕ) [NeZero q]

omit [NeZero q] in
theorem gridIndex_coe (r : ℝ) : gridIndex q (r:Torus) = (⌊(q:ℝ)*r⌋ : ℤ) := by
  have he := coe_circleCoord (r:Torus)
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp he)
  change z • (1:ℝ) = circleCoord (r:Torus) - r at hz
  rw [zsmul_eq_mul,mul_one] at hz
  have hqr : (q:ℝ)*circleCoord (r:Torus) = (q:ℝ)*r + ((q:ℤ)*z:ℤ) := by push_cast; nlinarith only [congrArg ((q:ℝ)*·) hz]
  rw [gridIndex,hqr,Int.floor_add_intCast,Int.cast_add,Int.cast_mul]
  simp

theorem gridIndex_shift (j : ZMod q) (x : Torus) :
    gridIndex q (ZMod.toAddCircle j + x) = j + gridIndex q x := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  conv_lhs => rw [ZMod.toAddCircle_apply,← coe_circleCoord x,← AddCircle.coe_add,gridIndex_coe]
  rw [show (q:ℝ)*(j.val/q + circleCoord x) = (q:ℝ)*circleCoord x + (j.val:ℤ) by push_cast; field_simp; ring]
  rw [Int.floor_add_intCast,Int.cast_add]
  simp [gridIndex,add_comm]

private theorem floor_add_cases (u v : ℝ) :
    ⌊u+v⌋ = ⌊u⌋+⌊v⌋ ∨ ⌊u+v⌋ = ⌊u⌋+⌊v⌋+1 := by
  have h₁ : ⌊u⌋+⌊v⌋ ≤ ⌊u+v⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le u, Int.floor_le v])
  have h₂ : ⌊u+v⌋ < ⌊u⌋+⌊v⌋+2 := Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one u,Int.lt_floor_add_one v])
  omega

omit [NeZero q] in
theorem gridIndex_carry (x y : Torus) : gridIndex q (x+y) = gridIndex q x + gridIndex q y ∨
    gridIndex q (x+y) = gridIndex q x + gridIndex q y + 1 := by
  have he : x+y = ((circleCoord x+circleCoord y:ℝ):Torus) := by simp [AddCircle.coe_add,coe_circleCoord]
  rw [he,gridIndex_coe,mul_add]
  rcases floor_add_cases ((q:ℝ)*circleCoord x) ((q:ℝ)*circleCoord y) with h | h
  · left; simp [h,gridIndex]
  · right; simp [h,gridIndex]

theorem gridIndex_remainder (x : Torus) : ∃ r : ℝ, r ∈ Ico 0 (1/(q:ℝ)) ∧
    x = ZMod.toAddCircle (gridIndex q x) + (r:Torus) := by
  let v := (q:ℝ)*circleCoord x
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨(v-⌊v⌋)/q,⟨div_nonneg (sub_nonneg.mpr (Int.floor_le v)) hq.le,
    (div_lt_div_iff_of_pos_right hq).mpr (by linarith [Int.lt_floor_add_one v])⟩,?_⟩
  rw [gridIndex,ZMod.toAddCircle_intCast,← AddCircle.coe_add]
  conv_lhs => rw [← coe_circleCoord x]
  apply congrArg (fun r : ℝ => (r:Torus))
  change circleCoord x = (⌊v⌋:ℝ)/q + (v-⌊v⌋)/q
  rw [← add_div,add_sub_cancel]; exact (mul_div_cancel_left₀ _ hq.ne').symm

theorem dist_lt_grid_mesh {x y : Torus} (h : gridIndex q x = gridIndex q y) :
    dist x y < 1/(q:ℝ) := by
  obtain ⟨u,hu,hx⟩ := gridIndex_remainder q x
  obtain ⟨v,hv,hy⟩ := gridIndex_remainder q y
  calc
    dist x y = dist (u:Torus) (v:Torus) := by conv_lhs => rw [hx,hy,h,dist_add_left]
    _ = ‖((u-v:ℝ):Torus)‖ := by rw [dist_eq_norm,AddCircle.coe_sub]
    _ ≤ ‖u-v‖ := QuotientAddGroup.norm_mk_le_norm
    _ < _ := by rw [Real.norm_eq_abs,abs_lt]; constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

def gridSet (W : Finset (ZMod q)) : Set Torus := {x | gridIndex q x ∈ W}

omit [NeZero q] in
theorem gridIndex_measurable : Measurable (gridIndex q) := by
  have h : Measurable circleCoord := measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
  exact (measurable_of_countable (fun z : ℤ => (z:ZMod q))).comp ((measurable_const.mul h).floor)

omit [NeZero q] in
theorem gridSet_measurable (W : Finset (ZMod q)) : MeasurableSet (gridSet q W) :=
  (W.finite_toSet.measurableSet).preimage (gridIndex_measurable q)

/-- Integration against the residue of a Haar-uniform point is the uniform
finite average. Average over all grid translations before integrating. -/
theorem grid_integral (F : ZMod q → ℝ) :
    (∫ x, F (gridIndex q x) ∂torusHaar) = (∑ j, F j)/(q:ℝ) := by
  have hi (j : ZMod q) : Integrable (fun x => F (j+gridIndex q x)) torusHaar := by
    apply (MemLp.of_bound (p := 1) ((measurable_of_countable (fun i => F (j+i))).comp (gridIndex_measurable q)).aestronglyMeasurable (∑ i, ‖F i‖) ?_).integrable le_rfl
    exact ae_of_all _ fun x => Finset.single_le_sum (fun k _ => norm_nonneg (F k)) (Finset.mem_univ _)
  have hs (j : ZMod q) : (∫ x, F (j+gridIndex q x) ∂torusHaar) = ∫ x, F (gridIndex q x) ∂torusHaar := by
    simp_rw [← gridIndex_shift]
    exact integral_add_left_eq_self (μ := torusHaar) (fun x => F (gridIndex q x)) (ZMod.toAddCircle j)
  have hr (x : Torus) : (∑ j : ZMod q, F (j+gridIndex q x)) = ∑ j, F j :=
    Fintype.sum_equiv (Equiv.addRight (gridIndex q x)) _ _ (fun _ => rfl)
  have h := integral_finsetSum (μ := torusHaar) Finset.univ (fun j _ => hi j)
  simp_rw [hr,hs] at h
  simpa [ZMod.card,eq_div_iff (show (q:ℝ) ≠ 0 by exact_mod_cast NeZero.ne q),mul_comm] using h.symm

theorem gridSet_volume (W : Finset (ZMod q)) : torusHaar.real (gridSet q W) = W.card/(q:ℝ) := by
  classical
  have h := grid_integral q (fun j => if j ∈ W then (1:ℝ) else 0)
  have he : (fun x => if gridIndex q x ∈ W then (1:ℝ) else 0) = (gridSet q W).indicator (fun _ => (1:ℝ)) := by
    funext x; by_cases hx : gridIndex q x ∈ W <;> simp [Set.indicator,gridSet,hx]
  rw [he,integral_indicator_const _ (gridSet_measurable q W)] at h
  simpa [Finset.sum_ite_mem] using h

end Littlewood
