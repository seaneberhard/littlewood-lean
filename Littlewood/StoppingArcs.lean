module

public import Littlewood.DenseArcs

@[expose] public section

/-! Fundamental-domain cells, bisection, and enlargement of dense cells. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Littlewood

private def cellCoord (x : Torus) : ℝ := (AddCircle.measurableEquivIoc (1:ℝ) 0 x).val

def circleCell (a b : ℝ) : Set Torus := cellCoord ⁻¹' Ioc a b

theorem circleCell_measurable (a b : ℝ) : MeasurableSet (circleCell a b) :=
  measurableSet_Ioc.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable)

theorem circleCell_univ : circleCell 0 1 = univ := by
  apply eq_univ_of_forall; intro x
  simpa [circleCell,cellCoord] using (AddCircle.equivIoc (1:ℝ) 0 x).property

theorem circleCell_volume {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    torusHaar.real (circleCell a b) = b-a := by
  have hvol : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  have he : ((fun t : ℝ => (t:Torus)) ⁻¹' circleCell a b) ∩ Ioc 0 (0+1) = Ioc a b := by
    have coord (t : ℝ) (ht : t ∈ Ioc 0 (0+1:ℝ)) : cellCoord (t:Torus) = t :=
      congrArg Subtype.val ((AddCircle.equivIoc (1:ℝ) 0).apply_symm_apply ⟨t,ht⟩)
    ext t; constructor
    · rintro ⟨h,ht⟩; change cellCoord (t:Torus) ∈ Ioc a b at h; simpa [coord t ht] using h
    · intro h
      have ht : t ∈ Ioc 0 (0+1:ℝ) := ⟨ha.trans_lt h.1,by linarith [h.2]⟩
      refine ⟨?_,ht⟩; change cellCoord (t:Torus) ∈ Ioc a b; rwa [coord t ht]
  rw [Measure.real,← hvol,AddCircle.add_projection_respects_measure (1:ℝ) 0 (circleCell_measurable a b),he,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem circleCell_split {a m b : ℝ} (ha : a ≤ m) (hb : m ≤ b) :
    circleCell a b = circleCell a m ∪ circleCell m b := by
  ext x; change (_ < _ ∧ _ ≤ _) ↔ (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _)
  constructor
  · intro h; rcases le_or_gt (cellCoord x) m with hu|hu
    · exact Or.inl ⟨h.1,hu⟩
    · exact Or.inr ⟨hu,h.2⟩
  · rintro (h|h)
    · exact ⟨h.1,h.2.trans hb⟩
    · exact ⟨ha.trans_lt h.1,h.2⟩

theorem circleCell_disjoint (a m b : ℝ) : Disjoint (circleCell a m) (circleCell m b) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1

theorem circleCell_in_ball {a b : ℝ} :
    circleCell a b ⊆ Metric.closedBall (((a+b)/2:ℝ):Torus) ((b-a)/2) := by
  intro x hx
  have hp : (cellCoord x:Torus) = x := (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply x
  change a < cellCoord x ∧ cellCoord x ≤ b at hx
  change dist x _ ≤ _
  rw [← hp,dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)

theorem cell_diameter {a b : ℝ} {x y : Torus} (hx : x ∈ circleCell a b) (hy : y ∈ circleCell a b) :
    dist x y ≤ b-a := by
  have Hx := circleCell_in_ball hx
  have Hy := circleCell_in_ball hy
  rw [Metric.mem_closedBall] at Hx Hy
  linarith [dist_triangle_right x y (((a+b)/2:ℝ):Torus)]

private theorem ball_eq_closedArc (t R : ℝ) :
    Metric.closedBall (t:Torus) R = closedCircleArc (t-R) (t+R) := by
  ext x; constructor
  · intro hx
    let u := (AddCircle.equivIoc (1:ℝ) (-1/2) (x-(t:Torus)))
    have hrep : ((u:ℝ):Torus) = x-(t:Torus) := (AddCircle.equivIoc (1:ℝ) (-1/2)).symm_apply_apply _
    have hu : |(u:ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
    have hnorm := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := (u:ℝ)) one_ne_zero).mpr (by simpa using hu)
    change dist x (t:Torus) ≤ R at hx
    rw [dist_eq_norm,← hrep,hnorm,abs_le] at hx
    exact ⟨t+(u:ℝ),⟨by linarith [hx.1],by linarith [hx.2]⟩,by change ((t+(u:ℝ):ℝ):Torus) = x; rw [AddCircle.coe_add,hrep]; abel⟩
  · rintro ⟨y,hy,rfl⟩
    change dist (y:Torus) (t:Torus) ≤ R
    rw [dist_eq_norm,← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)

def localizationDilation (ε Γ : ℝ) : ℕ := 4*⌈2/(ε/Γ)⌉₊+1

theorem dense_cell_enlargement (Q : ThickProgression) {a b ε Γ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hε : 0 < ε) (hΓ : 1 ≤ Γ)
    (hdense : ε*torusHaar.real (circleCell a b) < torusHaar.real (Q.carrier ∩ circleCell a b)) :
    Metric.closedBall (((a+b)/2:ℝ):Torus) (Γ*((b-a)/2)) ⊆ localizationDilation ε Γ • Q.carrier := by
  let t := (a+b)/2
  let R := Γ*((b-a)/2)
  have hpos : 0 < Γ := by linarith
  have hs : circleCell a b ⊆ Metric.closedBall (t:Torus) R :=
    circleCell_in_ball.trans (Metric.closedBall_subset_closedBall (le_mul_of_one_le_left (by linarith) hΓ))
  have hvol : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  have hsize : torusHaar.real (Metric.closedBall (t:Torus) R) ≤ 2*R := by
    rw [Measure.real,← hvol,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (le_min (by norm_num) (by dsimp [R]; have := sub_pos.mpr hab; positivity))]
    exact min_le_right _ _
  have hsmall := mul_le_mul_of_nonneg_left hsize (div_nonneg hε.le hpos.le)
  rw [circleCell_volume ha hab.le hb] at hdense
  have hh : (ε/Γ)*(2*R) = ε*(b-a) := by dsimp [R]; field_simp; ring
  rw [hh] at hsmall
  have HD := (hsmall.trans_lt hdense).trans_le (measureReal_mono (inter_subset_inter_right _ hs))
  rw [ball_eq_closedArc] at HD ⊢
  exact dense_arc_dilate Q _ _ (div_pos hε hpos) HD

end Littlewood
