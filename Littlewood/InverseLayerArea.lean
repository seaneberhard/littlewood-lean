module

public import Littlewood.InverseLayerBound
public import Littlewood.IntervalLayer
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Relative areas of subgraphs. Subtracting the two indicators before
applying Fubini allows the individual areas to be infinite. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.InverseLayer

private def bar (a t : ℝ) : ℝ := (Ioc 0 a).indicator (fun _ => 1) t

private theorem bar_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun y : α × ℝ => bar (f y.1) y.2) := by
  let s : Set (α × ℝ) := {y | 0 < y.2 ∧ y.2 ≤ f y.1}
  have ms : MeasurableSet s :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (hf.comp measurable_fst))
  exact measurable_const.indicator ms

private theorem bar_int (a : ℝ) : Integrable (bar a) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by simp)

private theorem bar_slice {a h : ℝ} (hn : 0 ≤ h) :
    (∫ t in Ioi h, bar a t)=max (a-h) 0 := by
  unfold bar
  rw [integral_indicator_const (1:ℝ) measurableSet_Ioc,smul_eq_mul,mul_one,measureReal_restrict_apply measurableSet_Ioc]
  have eq : Ioc 0 a ∩ Ioi h=Ioc h a := by
    ext t; exact ⟨fun ⟨x,y⟩ => ⟨y,x.2⟩,fun x => ⟨⟨hn.trans_lt x.1,x.2⟩,x.1⟩⟩
  rw [eq,Real.volume_real_Ioc]

private theorem bar_mono {a b : ℝ} (ab : a ≤ b) (t : ℝ) : bar a t ≤ bar b t := by
  by_cases m : t ∈ Ioc 0 a
  · have n : t ∈ Ioc 0 b := ⟨m.1,m.2.trans ab⟩
    simp [bar,m,n]
  · rw [bar,indicator_of_notMem m]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem bar_variation {a b h : ℝ} (hn : 0 ≤ h) :
    (∫ t in Ioi h,‖bar a t-bar b t‖) ≤ |a-b| := by
  have ordered {x y : ℝ} (xy : x ≤ y) : max (y-h) 0-max (x-h) 0 ≤ y-x := by
    rcases le_total h x with hx|hx
    · rw [max_eq_left (sub_nonneg.mpr (hx.trans xy)),max_eq_left (sub_nonneg.mpr hx)]; linarith
    · rw [max_eq_right (sub_nonpos.mpr hx),sub_zero,max_le_iff]; constructor <;> linarith
  rcases le_total a b with ab|ba
  · simp_rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (bar_mono ab _)),neg_sub]
    rw [integral_sub (bar_int b).integrableOn (bar_int a).integrableOn,bar_slice hn,bar_slice hn,abs_of_nonpos (sub_nonpos.mpr ab),neg_sub]
    exact ordered ab
  · simp_rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (bar_mono ba _))]
    rw [integral_sub (bar_int a).integrableOn (bar_int b).integrableOn,bar_slice hn,bar_slice hn,abs_of_nonneg (sub_nonneg.mpr ba)]
    exact ordered ba

private theorem regular_bars {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f g : α → ℝ} (fm : Measurable f) (gm : Measurable g) (di : Integrable (fun x => f x-g x) μ)
    {h : ℝ} (hn : 0 ≤ h) :
    Integrable (fun y : α × ℝ => bar (f y.1) y.2-bar (g y.1) y.2) (μ.prod (volume.restrict (Ioi h))) := by
  have m := (bar_meas fm).sub (bar_meas gm)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun x => ((bar_int (f x)).sub (bar_int (g x))).integrableOn),?_⟩
  apply di.abs.mono' ((m.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact bar_variation (a := f x) (b := g x) hn

/-- An inverse-layer superlevel estimate transferred to any tail, including
the whole positive half-line when the cutoff is zero. -/
theorem relative_area {f g L B : ℝ → ℝ} (fm : Measurable f) (gm : Measurable g)
    (di : IntegrableOn (fun u => f u-g u) (Ioi 0))
    {h : ℝ} (hn : 0 ≤ h) (li : IntegrableOn (fun t => L t-B t) (Ioi h))
    (Ln : ∀ t,h < t → 0 ≤ L t)
    (upper : ∀ u t,0 < u → h < t → t ≤ f u → u ≤ L t)
    (exactRef : ∀ u t,0 < u → h < t → (t ≤ g u ↔ u ≤ B t))
    (Bn : ∀ t,h < t → 0 ≤ B t) :
    (∫ u in Ioi (0:ℝ),max (f u-h) 0-max (g u-h) 0) ≤ ∫ t in Ioi h,L t-B t := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let ν := volume.restrict (Ioi h)
  let D (u t : ℝ) := bar (f u) t-bar (g u) t
  have whole : Integrable (fun y : ℝ×ℝ => D y.1 y.2) (μ.prod ν) := regular_bars fm gm di hn
  have horizontal (u : ℝ) : (∫ t,D u t ∂ν)=max (f u-h) 0-max (g u-h) 0 := by
    rw [show (∫ t,D u t ∂ν)=_ from integral_sub (bar_int (f u)).integrableOn (bar_int (g u)).integrableOn,
      bar_slice hn,bar_slice hn]
  rw [← integral_congr_ae (.of_forall horizontal),integral_integral_swap whole]
  apply integral_mono_ae whole.integral_prod_right li
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi h) measurableSet_Ioi] with t ht
  have tp := hn.trans_lt ht
  have dom : ∀ᵐ u ∂μ, bar (f u) t ≤ bar (L t) u := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    by_cases e : t ≤ f u
    · have v : u ∈ Ioc 0 (L t) := ⟨hu,upper u t hu ht e⟩
      simp [bar,indicator_of_mem (show t ∈ Ioc 0 (f u) from ⟨tp,e⟩),v]
    · rw [bar,indicator_of_notMem (fun m : t ∈ Ioc 0 (f u) => e m.2)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have eq : (fun u => bar (g u) t)=ᵐ[μ] bar (B t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    change 0 < u at hu
    simp only [bar,Set.indicator_apply,mem_Ioc,hu,tp,true_and,exactRef u t hu ht]
  have meas : Measurable (fun u => bar (f u) t) := (bar_meas fm).comp (measurable_id.prodMk measurable_const)
  have fi : Integrable (fun u => bar (f u) t) μ := by
    apply (bar_int (L t)).integrableOn.mono' meas.aestronglyMeasurable
    filter_upwards [dom] with u b
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ bar (f u) t from Set.indicator_nonneg (fun _ _ => zero_le_one) t)]; exact b
  have gi : Integrable (fun u => bar (g u) t) μ := (bar_int (B t)).integrableOn.congr eq.symm
  change (∫ u,bar (f u) t-bar (g u) t ∂μ) ≤ _
  rw [integral_sub fi gi,integral_congr_ae eq]
  have b := integral_mono_ae fi (bar_int (L t)).integrableOn dom
  have mean {c : ℝ} (cn : 0 ≤ c) : (∫ u,bar c u ∂μ)=c := by
    simpa only [sub_zero,max_eq_left cn] using (bar_slice (a := c) (h := 0) le_rfl)
  rw [mean (Ln t ht)] at b; rw [mean (Bn t ht)]; linarith

end Littlewood.InverseLayer
