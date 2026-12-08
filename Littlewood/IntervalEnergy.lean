module

public import Littlewood.IntervalDiagram
public import Littlewood.ExcessLayer

@[expose] public section

/-! Translation and an integral shear of the interval have zero excess,
even though its separate first moments diverge. -/
noncomputable section
open MeasureTheory Finset Filter UnitAddTorus
open scoped Topology
namespace Littlewood

theorem zero_integral_of_truncated_norm_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℂ) (mf : Measurable f) (mg : Measurable g)
    (diff : Integrable (fun x => ‖f x‖-‖g x‖) μ)
    (law : ∀ k : ℕ,(∫ x,min ‖f x‖ (k:ℝ) ∂μ)=∫ x,min ‖g x‖ (k:ℝ) ∂μ) :
    (∫ x,‖f x‖-‖g x‖ ∂μ)=0 := by
  let S (k : ℕ) (x : Ω) := min ‖f x‖ (k:ℝ)-min ‖g x‖ (k:ℝ)
  have int (h : Ω → ℂ) (mh : Measurable h) (k : ℕ) : Integrable (fun x => min ‖h x‖ (k:ℝ)) μ :=
    Integrable.mono' (integrable_const (k:ℝ)) (mh.norm.min measurable_const).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg _))]; exact min_le_right ..)
  have hz (k : ℕ) : (∫ x,S k x ∂μ)=0 := by dsimp only [S]; rw [integral_sub (int f mf k) (int g mg k),law,sub_self]
  have lim : Tendsto (fun k => ∫ x,S k x ∂μ) atTop (𝓝 (∫ x,‖f x‖-‖g x‖ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |‖f x‖-‖g x‖|)
      (fun k => ((int f mf k).sub (int g mg k)).aestronglyMeasurable) diff.abs
    · intro k; apply ae_of_all; intro x
      simpa only [S,Pi.sub_apply,Real.norm_eq_abs,sub_self,abs_zero,max_eq_left (abs_nonneg (‖f x‖-‖g x‖))] using
        abs_min_sub_min_le_max ‖f x‖ (k:ℝ) ‖g x‖ (k:ℝ)
    · apply ae_of_all; intro x
      obtain ⟨n,hn⟩ := exists_nat_ge (max ‖f x‖ ‖g x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have h : max ‖f x‖ ‖g x‖ ≤ (k:ℝ) := hn.trans (by exact_mod_cast hk)
      simp [S,min_eq_left ((le_max_left ..).trans h),min_eq_left ((le_max_right ..).trans h)]
  simp only [hz] at lim
  exact (tendsto_nhds_unique lim tendsto_const_nhds)

namespace Diagrams

def shear (d : ℤ) : UnitAddTorus Bool →+ UnitAddTorus Bool where
  toFun x := fun i => if i then x true+d • x false else x false
  map_zero' := by ext i; cases i <;> simp
  map_add' x y := by ext i; cases i <;> simp [zsmul_add]; abel

theorem shear_preserving (d : ℤ) : MeasurePreserving (shear d) (productHaar Bool) (productHaar Bool) := by
  apply AddMonoidHom.measurePreserving
  · apply continuous_pi; intro i; cases i
    · exact continuous_apply false
    · exact (continuous_apply true).add ((continuous_apply false).zsmul d)
  · intro y
    refine ⟨shear (-d) y,?_⟩; ext i; cases i <;> simp [shear]
  · rfl

theorem Diagram.interval_norm_law (G : Diagram) (h : G.IsInterval) :
    ∃ d : ℤ,∀ᵐ x ∂productHaar Bool,‖G.eval x‖=‖intervalModel (shear d x)‖ := by
  obtain ⟨a,b,ev⟩ := G.interval_evaluation h
  refine ⟨b-a,?_⟩
  let π₀ : UnitAddTorus Bool →+ Torus := Pi.evalAddMonoidHom _ false
  have mp : MeasurePreserving π₀ (productHaar Bool) AddCircle.haarAddCircle :=
    AddMonoidHom.measurePreserving (continuous_apply false) (fun t => ⟨fun _ => t,rfl⟩) (by simp)
  filter_upwards [mp.quasiMeasurePreserving.ae nonzero_character_ae] with x hx
  rw [ev x hx]
  have w : fourier 1 (shear (b-a) x true)=fourier 1 (x true)*fourier (b-a) (x false) := by
    simp [fourier_apply,shear,AddCircle.toCircle_add,Circle.coe_mul]
  have shift : fourier a (x false)*fourier (b-a) (x false)=fourier b (x false) := by rw [← fourier_add]; congr 2; abel
  have e : fourier a (x false)-fourier b (x false)*fourier 1 (x true)=
      fourier a (x false)*(1-fourier 1 (shear (b-a) x true)) := by rw [w,← shift]; ring
  rw [e,norm_div,norm_mul,norm_character,one_mul,intervalModel,norm_div]; rfl

theorem Diagram.interval_energy_zero (G : Diagram) (h : G.IsInterval) : G.energy=0 := by
  obtain ⟨d,law⟩ := G.interval_norm_law h
  have mb : Measurable intervalModel := (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply true))).div
    (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply false)))
  have mp := shear_preserving d
  apply zero_integral_of_truncated_norm_law _ _ _ (mb.add (sitePolynomial G.sites).continuous.measurable) mb G.integrable_excess
  intro k
  let F (x : UnitAddTorus Bool) := min ‖intervalModel x‖ (k:ℝ)
  calc
    _ = ∫ x,F (shear d x) ∂productHaar Bool := integral_congr_ae (law.mono (fun x hx => congrArg (min · (k:ℝ)) hx))
    _ = _ := by
      have e := integral_map mp.measurable.aemeasurable (f := F) (by rw [mp.map_eq]; exact (mb.norm.min measurable_const).aestronglyMeasurable)
      rw [mp.map_eq] at e; exact e.symm

end Diagrams
end Littlewood
