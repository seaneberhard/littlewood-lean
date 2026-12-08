module

public import Littlewood.ScaleSpectrum
public import Littlewood.StrongAsymptotic

@[expose] public section

/-! Averaging over the q translated arcs recovers the whole common-step
window, including the factor of two from reflection. -/
noncomputable section
open Real MeasureTheory Finset Set
namespace Littlewood

private theorem gridArc_succ (q : ℕ) [NeZero q] (j : ZMod q) (s : ℝ) :
    gridArc j (s+1) = gridArc (j+ -1) s := by
  have h : ZMod.toAddCircle (1:ZMod q)=((1/(q:ℝ):ℝ):Torus) := by
    simpa only [Nat.cast_one] using ZMod.toAddCircle_natCast (N := q) 1
  have shift : -(j+ -1)= -j+1 := by abel
  unfold gridArc
  rw [shift,map_add,h,add_div,AddCircle.coe_add]
  exact (add_left_comm _ _ _).trans (by abel)

private theorem gridMass_periodic (P : ProgressionSum) (q : ℕ) [NeZero q] :
    Function.Periodic (gridMass P (q := q)) 1 := by
  intro s
  let F (j : ZMod q) := ‖progressionSpectrum P (gridArc j s)‖
  have translate : (∑ j : ZMod q, F (j+ -1))=∑ j : ZMod q,F j :=
    Equiv.sum_comp (Equiv.addRight (-1:ZMod q)) F
  unfold gridMass
  simp_rw [gridArc_succ]
  exact congrArg ((q:ℝ)⁻¹ * ·) translate

private theorem gridMass_even (P : ProgressionSum) (q : ℕ) [NeZero q] (s : ℝ) :
    gridMass P (q := q) (-s)=gridMass P (q := q) s := by
  unfold gridMass; congr 1; apply Fintype.sum_equiv (Equiv.neg _); intro j
  have eq : gridArc j (-s)= -gridArc (-j) s := by simp [gridArc,neg_div]; abel
  rw [eq,progressionSpectrum_even_norm]; rfl

theorem gridMass_window (P : ProgressionSum) (q : ℕ) [NeZero q] {t a : ℝ}
    (ha : 0 ≤ a) (hhalf : a ≤ 1/2) (hb : a ≤ 1/(2*t)) :
    2*(∫ s in (0:ℝ)..a,gridMass P (q := q) s) ≤
      ∫ x in frequencyWindow q t,‖progressionSpectrum P x‖ ∂torusHaar := by
  let φ := (gridMass_periodic P q).lift
  have lift (s : ℝ) : φ (s:Torus)=gridMass P s := rfl
  have hφ : Continuous φ := continuous_coinduced_dom.mpr (gridMass_continuous P)
  have nn (x : Torus) : 0 ≤ φ x := by induction x using QuotientAddGroup.induction_on with
                                      | _ s => exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (sum_nonneg (fun _ _ => norm_nonneg _))
  have even (x : Torus) : φ (-x)=φ x := by induction x using QuotientAddGroup.induction_on with
                                           | _ s => exact gridMass_even P q s
  have low := even_window_arc φ hφ nn even 1 ha hhalf (by simpa using hb)
  simp only [lift] at low
  let W := frequencyWindow q t
  let A := frequencyWindow 1 t
  have mw : MeasurableSet W := measurableSet_le (continuous_id.nsmul q).norm.measurable measurable_const
  have ma : MeasurableSet A := measurableSet_le (continuous_id.nsmul 1).norm.measurable measurable_const
  have pre (x : Torus) : q • x ∈ A ↔ x ∈ W := by simp [A,W,frequencyWindow]
  have pull (x : Torus) : φ (q • x)=(q:ℝ)⁻¹*∑ j : ZMod q,‖progressionSpectrum P (ZMod.toAddCircle (-j)+x)‖ := by
    induction x using QuotientAddGroup.induction_on with
    | _ s =>
      change φ (q • (s:Torus))=_
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,lift]
      simp [gridMass,gridArc,NeZero.ne q]
  have pres := Measure.measurePreserving_zsmul torusHaar (show (q:ℤ) ≠ 0 by exact_mod_cast NeZero.ne q)
  have mp : Measure.map (fun x : Torus => q • x) torusHaar=torusHaar := by simpa only [natCast_zsmul] using pres.map_eq
  have trans : (∫ x in A,φ x ∂torusHaar)=∫ x in W,φ (q • x) ∂torusHaar := by
    have it := integral_map (μ := torusHaar) (φ := fun x : Torus => q • x)
      (f := A.indicator φ) (continuous_id.nsmul q).aemeasurable (hφ.measurable.indicator ma).aestronglyMeasurable
    rw [mp] at it
    rw [← integral_indicator ma,← integral_indicator mw,it]
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ W <;> simp [hx,pre,Set.indicator_apply])
  have shift (j : ZMod q) : (∫ x in W,‖progressionSpectrum P (ZMod.toAddCircle (-j)+x)‖ ∂torusHaar)=
      ∫ x in W,‖progressionSpectrum P x‖ ∂torusHaar := by
    let z := ZMod.toAddCircle (-j)
    have zero : q • z=0 := by dsimp only [z]; rw [← map_nsmul,nsmul_eq_mul]; simp
    have inv (x : Torus) : z+x ∈ W ↔ x ∈ W := by simp only [W,frequencyWindow,Set.mem_setOf_eq,nsmul_add,zero,zero_add]
    let F (x : Torus) := ‖progressionSpectrum P x‖
    have e (x : Torus) : W.indicator (fun u => F (z+u)) x = W.indicator F (z+x) := by
      by_cases h : x ∈ W <;> simp [Set.indicator_apply,inv,h]
    change (∫ x in W,F (z+x) ∂torusHaar)=_
    rw [← integral_indicator mw]; simp_rw [e]
    exact (integral_add_left_eq_self (μ := torusHaar) (W.indicator F) z).trans (integral_indicator mw)
  have hi (j : ZMod q) : IntegrableOn (fun x => ‖progressionSpectrum P (ZMod.toAddCircle (-j)+x)‖) W torusHaar :=
    (((progressionSpectrum P).continuous.norm.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (μ := torusHaar) (HasCompactSupport.of_compactSpace _)).integrableOn
  apply low.trans_eq; rw [trans]; simp_rw [pull]; rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  simp only [shift,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne q : (q:ℝ) ≠ 0),one_mul,W]

end Littlewood
