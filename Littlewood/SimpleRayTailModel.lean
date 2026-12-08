module

public import Littlewood.SimpleRayKernel
public import Littlewood.IntervalAuxiliaryScales

@[expose] public section

/-! The high-scale excess on the normalized two-torus. Fubini is applied
to the signed difference, which is absolutely integrable. -/
noncomputable section
open MeasureTheory Real Set Finset
open scoped Classical
namespace Littlewood.Diagrams.SimpleRay
open InverseLayer

def amplitude (X : Finset (ℤ×ℤ)) (z v : Torus) := model z v+extraSum X z v

def highExcess (X : Finset (ℤ×ℤ)) (z v : Torus) := highKernel ‖amplitude X z v‖-highKernel ‖model z v‖

theorem norm_model (z v : Torus) : ‖model z v‖=chord v/chord z := norm_div ..

/-- A relative high-scale integral for a general measurable pair. -/
theorem relative_high {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f g : α → ℂ} (fm : Measurable f) (gm : Measurable g)
    (di : Integrable (fun x => ‖f x‖-‖g x‖) μ) :
    Integrable (fun x => highKernel ‖f x‖-highKernel ‖g x‖) μ ∧
      (∫ x,highKernel ‖f x‖-highKernel ‖g x‖ ∂μ)=
        ∫ t in Ioi (1:ℝ),∫ x,kernel ‖f x‖ t-kernel ‖g x‖ t ∂μ := by
  let D (x : α) (t : ℝ) := kernel ‖f x‖ t-kernel ‖g x‖ t
  let ν := volume.restrict (Ioi (1:ℝ))
  have sub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have whole : Integrable (fun y : α×ℝ => D y.1 y.2) (μ.prod ν) :=
    (integrated_kernel_difference f g fm gm di).1.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono_set volume sub))
  have e (x : α) : (∫ t,D x t ∂ν)=highKernel ‖f x‖-highKernel ‖g x‖ := by
    rw [show (∫ t,D x t ∂ν)=_ from integral_sub ((integrable_kernel _ (norm_nonneg (f x))).mono_set sub) ((integrable_kernel _ (norm_nonneg (g x))).mono_set sub),high_integral (norm_nonneg _),high_integral (norm_nonneg _)]
  exact ⟨whole.integral_prod_left.congr (.of_forall e),(integral_congr_ae (.of_forall e)).symm.trans (integral_integral_swap whole)⟩

theorem high_integrable (X : Finset (ℤ×ℤ)) :
    Integrable (fun p : Torus×Torus => highExcess X p.1 p.2) (torusHaar.prod torusHaar) := by
  apply (relative_high (model_meas.add (extra_cont X).measurable) model_meas ?_).1
  apply (integrable_const (X.card:ℝ)).mono' ((model_meas.add (extra_cont X).measurable).norm.sub model_meas.norm).aestronglyMeasurable
  apply ae_of_all; intro p; change |‖model p.1 p.2+extraSum X p.1 p.2‖-‖model p.1 p.2‖| ≤ _
  exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact extra_bound X _ _)

def chordWeight (v : Torus) := chord v/2

theorem chord_cont : Continuous chord := (continuous_const.sub (fourier 1).continuous).norm

theorem weighted_parts (X : Finset (ℤ×ℤ)) :
    let μ := torusHaar.prod torusHaar
    let E (p : Torus×Torus) := highExcess X p.1 p.2
    Integrable (fun p => rowWeight p.2*E p) μ ∧ Integrable (fun p => chordWeight p.2*E p) μ ∧
      (∫ p,E p ∂μ)=(∫ v : Torus,∫ z : Torus,rowWeight v*highExcess X z v ∂torusHaar ∂torusHaar)+
        ∫ z : Torus,∫ v : Torus,chordWeight v*highExcess X z v ∂torusHaar ∂torusHaar := by
  intro μ E
  have w (v : Torus) : ‖rowWeight v‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (weight_bounds _).1]; exact (weight_bounds _).2
  have c (v : Torus) : ‖chordWeight v‖ ≤ 1 := by
    have l := (weight_bounds v).1; rw [chordWeight,Real.norm_eq_abs,abs_of_nonneg (by unfold chord; positivity)]; dsimp only [rowWeight] at l; linarith only [l]
  have wi := (high_integrable X).bdd_mul (c := 1) (weight_cont.comp continuous_snd).aestronglyMeasurable (.of_forall fun p => w p.2)
  have ci := (high_integrable X).bdd_mul (c := 1) ((chord_cont.div_const 2).comp continuous_snd).aestronglyMeasurable (.of_forall fun p => c p.2)
  refine ⟨wi,ci,?_⟩
  have e (p) : E p=rowWeight p.2*E p+chordWeight p.2*E p := by dsimp only [rowWeight,chordWeight]; ring
  rw [integral_congr_ae (.of_forall e),integral_add (f := fun p => rowWeight p.2*E p) (g := fun p => chordWeight p.2*E p) wi ci,
    integral_prod_symm (fun p : Torus×Torus => rowWeight p.2*E p) wi,integral_prod (fun p : Torus×Torus => chordWeight p.2*E p) ci]

end Littlewood.Diagrams.SimpleRay

namespace Littlewood.Diagrams

/-- A single normalized extra set serves in both weighted parts of the
tail estimate. It has a negative row whenever the diagram is noninterval. -/
theorem Diagram.simple_ray_tail_model (G : Diagram) (sr : G.SimpleRays) (ni : ¬G.IsInterval) :
    ∃ X : Finset (ℤ×ℤ), (∃ p ∈ X,p.1 < 0) ∧ (∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1) ∧
      G.tail=∫ p : Torus×Torus,SimpleRay.highExcess X p.1 p.2 ∂torusHaar.prod torusHaar := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sr
  let Y := G.extra.image (fun p => (p.1+(a-b)*p.2-a,p.2))
  have off (p) (hp : p∈Y) : p.2 ≠ 0 ∧ p.2 ≠ 1 := by obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact G.off_rays q hq
  have ne : Y.Nonempty := (nonempty_iff_ne_empty.mpr (fun e => ni ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,e⟩)).image _
  obtain ⟨X,neg,good,orientation⟩ := SimpleRay.orient Y ne off
  refine ⟨X,neg,good,?_⟩
  let I : Diagram := ⟨G.α,G.β,∅,by simp⟩
  have intv : I.IsInterval := ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  let φ := edgeCoords 1 (a-b) 0 1
  let μ := torusHaar.prod torusHaar
  have mp := edgeCoords_preserves (p := 1) (q := a-b) (r := 0) (s := 1) (by ring)
  have dif : Integrable (fun x => ‖G.eval x‖-‖I.eval x‖) (productHaar Bool) := by
    apply (G.integrable_excess.sub I.integrable_excess).congr; exact .of_forall fun x => by dsimp; ring
  obtain ⟨whole,mean⟩ := SimpleRay.relative_high G.eval_measurable I.eval_measurable dif
  have tail : G.tail=∫ x,SimpleRay.highKernel ‖G.eval x‖-SimpleRay.highKernel ‖I.eval x‖ ∂productHaar Bool := by
    rw [mean,Diagram.tail]; apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
    have tp : 0<t := zero_lt_one.trans ht
    change G.layer t=∫ x,kernel ‖G.eval x‖ t-kernel ‖I.eval x‖ t ∂productHaar Bool
    rw [Diagram.layer,integral_sub (G.integrable_logLayer tp) (intervalLayer_formula tp).1,integral_sub (G.integrable_logLayer tp) (I.integrable_logLayer tp)]
    exact congrArg (_-·) (I.interval_logLayer intv tp).symm
  rw [tail,← integral_pullback mp whole.aestronglyMeasurable]
  have e : (fun p => SimpleRay.highKernel ‖G.eval (φ p)‖-SimpleRay.highKernel ‖I.eval (φ p)‖)=ᵐ[μ]
      (fun p => SimpleRay.highExcess X p.2 p.1) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := torusHaar)).ae nonzero_character_ae] with p reg
    obtain ⟨v,z⟩ := p
    have g := SimpleRay.presentation G ha hb z v reg
    have i := SimpleRay.presentation I ha hb z v reg
    simp only [I,Finset.image_empty,SimpleRay.extraSum,sum_empty,add_zero] at i
    change SimpleRay.highKernel ‖G.eval (edgeCoords 1 (a-b) 0 1 (v,z))‖-SimpleRay.highKernel ‖I.eval (edgeCoords 1 (a-b) 0 1 (v,z))‖=_
    rw [g,i,norm_mul,norm_mul,norm_character,one_mul,one_mul]
    unfold SimpleRay.highExcess SimpleRay.amplitude; rw [orientation z v reg]
  exact (integral_congr_ae e).trans (integral_prod_swap (f := fun p : Torus×Torus => SimpleRay.highExcess X p.1 p.2))

end Littlewood.Diagrams
