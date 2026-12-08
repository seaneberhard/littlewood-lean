module

public import Littlewood.ResonantProjection

@[expose] public section

/-! Equality in the projection inequality also holds after weighting
by any continuous real function on the endpoint torus. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate Classical
namespace Littlewood

theorem weighted_alignment {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ)
    (mp : MeasurePreserving (torusMatrix (coreMatrix M)) (productHaar (Fin r)) (productHaar Bool))
    (same : (∫ x : UnitAddTorus (Fin r),defectIncrement (torusMatrix M x) ∂productHaar (Fin r))=resonantExcess M)
    (h : C(UnitAddTorus Bool,ℝ)) :
    let u := torusMatrix (coreMatrix M)
    let g := projectedModel M
    (∫ x,h (u x)*(‖g (u x)+offSum M x‖-‖g (u x)‖) ∂productHaar (Fin r))=0 := by
  intro u g
  let B := coreMatrix M
  let I := offSites M
  let w (s : DefectSite a b) := M (.inr s)
  have off (s) (hs : s ∈ I) (c) : w s ≠ dualMatrix B c := fun eq =>
    (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _,c,eq⟩)
  have mb : Measurable intervalModel := (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply true))).div
    (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply false)))
  have mg : Measurable g := mb.add (resonantPolynomial M).continuous.measurable
  have align := (projected_norm_gain B mp I siteWeight w off g mg).2
  have dec := (projection_decomposition M mp).2
  rw [same] at dec
  have zeroGain : (∫ x,‖g (u x)+offSum M x‖-‖g (u x)‖ ∂productHaar (Fin r))=0 := by
    change resonantExcess M = resonantExcess M + (∫ x,‖g (u x)+offSum M x‖-‖g (u x)‖ ∂productHaar (Fin r)) at dec
    linarith only [dec]
  have ae := align zeroGain
  let v (y : UnitAddTorus Bool) : ℂ := (h y:ℂ)*normPhase (g y)
  have mv : Measurable v := (Complex.measurable_ofReal.comp h.continuous.measurable).mul
    ((Complex.continuous_conj.measurable.comp mg).div (Complex.measurable_ofReal.comp mg.norm))
  have cap (y : UnitAddTorus Bool) : ‖v y‖ ≤ ‖h‖ := by
    have phase : ‖normPhase (g y)‖ ≤ 1 := by
      simp only [normPhase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact div_self_le_one _
    dsimp only [v]; rw [norm_mul,Complex.norm_real]; exact (mul_le_mul_of_nonneg_left phase (norm_nonneg _)).trans (by rw [mul_one]; exact h.norm_coe_le_norm y)
  have lp := MemLp.of_bound (p := (2:ENNReal)) mv.aestronglyMeasurable ‖h‖ (.of_forall cap) (μ := productHaar Bool)
  let T (s : DefectSite a b) (x : UnitAddTorus (Fin r)) := mFourier (w s) x*v (u x)
  have it (s) : Integrable (T s) (productHaar (Fin r)) := by
    apply (MemLp.of_bound (p := (1:ENNReal))
      (((mFourier _).continuous.measurable.mul (mv.comp (torusMatrix_continuous B).measurable)).aestronglyMeasurable)
      ‖h‖ (.of_forall fun x => ?_)).integrable le_rfl
    change ‖mFourier (w s) x * v (u x)‖ ≤ ‖h‖
    rw [norm_mul,show ‖mFourier (w s) x‖=1 by simp [mFourier,norm_prod,fourier_apply,Circle.norm_coe],one_mul]; exact cap _
  have zero (s) (hs : s ∈ I) : (∫ x,T s x ∂productHaar (Fin r))=0 := off_lattice_mean_zero B mp _ (off s hs) v lp
  let F (x : UnitAddTorus (Fin r)) := ∑ s ∈ I,siteWeight s*T s x
  have fi : Integrable F (productHaar (Fin r)) := integrable_finsetSum _ fun s _ => (it s).const_mul _
  have fz : (∫ x,F x ∂productHaar (Fin r))=0 := by
    dsimp only [F]; rw [integral_finsetSum _ (fun s _ => (it s).const_mul _)]
    apply sum_eq_zero; intro s hs; rw [integral_const_mul,zero s hs,mul_zero]
  have rep (x) : F x=(h (u x):ℂ)*(normPhase (g (u x))*offSum M x) := by
    simp only [F,T,v,offSum,mul_sum]; apply sum_congr rfl; intro s _; ring
  calc
    _ = ∫ x,(F x).re ∂productHaar (Fin r) := by
      apply integral_congr_ae; filter_upwards [ae] with x hx
      rw [rep,Complex.re_ofReal_mul]; exact congrArg (h (u x)*·) hx
    _ = 0 := (integral_re fi).trans (by rw [fz]; rfl)

end Littlewood
