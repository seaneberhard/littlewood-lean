module

public import Littlewood.LimitTorus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

/-! Continuous test integrals identify projected limiting laws,
including normalized Haar as the marginal of a nonzero frequency. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace Littlewood

theorem real_torus_law {d e : Type*} [Fintype d] [Fintype e]
    (v : ℕ → d → ℤ) (M : d → e → ℤ)
    (stabilizes : ∀ c : d → ℤ,∀ᶠ n in atTop,((∑ i,c i*v n i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (f : C(UnitAddTorus d,ℝ)) :
    Tendsto (fun n => ∫ x : Torus,f (fun i => v n i • x) ∂AddCircle.haarAddCircle) atTop
      (𝓝 (∫ x : UnitAddTorus e,f (torusMatrix M x) ∂Measure.pi (fun _ => AddCircle.haarAddCircle))) := by
  let g : C(UnitAddTorus d,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have h := torus_law_of_relations v M stabilizes g
  simp only [g,ContinuousMap.coe_mk,integral_complex_ofReal] at h
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h

theorem projected_limit_law {X Y Z U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace U] [MeasurableSpace U]
    [BorelSpace U] [HasOuterApproxClosed U] (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure ν]
    (target : Measure U) [IsProbabilityMeasure target] (v : ℕ → Y → X) (u : Z → X) (hu : Continuous u)
    (p : X → U) (hp : Continuous p)
    (law : ∀ f : C(X,ℝ),Tendsto (fun n => ∫ x,f (v n x) ∂μ) atTop (𝓝 (∫ x,f (u x) ∂ν)))
    (proj : ∀ f : C(U,ℝ),Tendsto (fun n => ∫ x,f (p (v n x)) ∂μ) atTop (𝓝 (∫ x,f x ∂target))) :
    MeasurePreserving (fun x => p (u x)) ν target := by
  have meas : Measurable (fun x => p (u x)) := (hp.comp hu).measurable
  refine ⟨meas,ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => ?_)⟩
  rw [integral_map meas.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (law (f.toContinuousMap.comp ⟨p,hp⟩)) (proj f.toContinuousMap)

theorem frequency_marginal {d e : Type*} [Fintype d] [Fintype e]
    (v : ℕ → d → ℤ) (M : d → e → ℤ)
    (stabilizes : ∀ c : d → ℤ,∀ᶠ n in atTop,((∑ i,c i*v n i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (i : d) (nz : ∀ n,v n i ≠ 0) :
    MeasurePreserving (fun x => torusMatrix M x i) (Measure.pi (fun _ => AddCircle.haarAddCircle)) AddCircle.haarAddCircle := by
  apply projected_limit_law AddCircle.haarAddCircle _ _ (fun n x i => v n i • x) (torusMatrix M) (torusMatrix_continuous M)
    (fun x => x i) (continuous_apply i) (real_torus_law v M stabilizes)
  intro f
  apply tendsto_const_nhds.congr; intro n
  have h := Measure.measurePreserving_zsmul (AddCircle.haarAddCircle : Measure Torus) (nz n)
  have eq := integral_map h.measurable.aemeasurable (f := (f : Torus → ℝ)) (by rw [h.map_eq]; exact f.continuous.aestronglyMeasurable)
  rwa [h.map_eq] at eq

theorem nonzero_character_ae : ∀ᵐ x : Torus ∂AddCircle.haarAddCircle,1-fourier 1 x ≠ 0 := by
  have avoid : ∀ᵐ x : Torus ∂AddCircle.haarAddCircle,x ≠ 0 := by
    have vol : (volume : Measure Torus)=AddCircle.haarAddCircle := by simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
    rw [ae_iff,← vol]; change volume {x : Torus | ¬ x ≠ 0}=0
    simp only [not_not,Set.setOf_eq_eq_singleton]; rw [← Metric.closedBall_zero,AddCircle.volume_closedBall]; norm_num
  filter_upwards [avoid] with x hx
  intro zero
  apply hx
  apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
  apply Subtype.ext
  simpa only [← fourier_one,fourier_eval_zero] using (sub_eq_zero.mp zero).symm

end Littlewood
