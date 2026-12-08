module

public import Littlewood.ProgressionComparison
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Integrating the two-frequency superlevel bound of Lemma 2.26. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

/-- A capped reciprocal kernel with a quadratic and linear tail has
the stated logarithmic integral on every measurable window. -/
theorem overlap_integral_of_levels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (V : Set Ω)
    {m t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ)
    (hc : ∀ x, g x ≤ m) (hlevel : ∀ x ≥ t, μ.real {y | x < g y} ≤ 1/x^2+γ/x) :
    (∫ y in V, g y ∂μ) ≤ t*μ.real V+1/t+γ*max 0 (log (m/t)) := by
  let ν := μ.restrict V
  have hi : Integrable g ν := (MemLp.of_bound (p := 1) hg.aestronglyMeasurable m
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 _)]; exact hc _)).integrable le_rfl
  let F (x : ℝ) := ν.real {y | x < g y}
  have F₀ (x) : 0 ≤ F x := measureReal_nonneg
  have FB (x) : F x ≤ μ.real V := by
    apply (measureReal_mono (μ := ν) (Set.subset_univ _)).trans_eq
    simp [ν,measureReal_restrict_apply_univ]
  have FM : Measurable F := Antitone.measurable (fun x y h => measureReal_mono (fun z hz => h.trans_lt hz))
  have FI (a b : ℝ) : IntegrableOn F (Ioc a b) := by
    apply (MemLp.of_bound (p := 1) FM.aestronglyMeasurable (μ.real V) (ae_of_all _ fun x => ?_)).integrable le_rfl
    rw [Real.norm_of_nonneg (F₀ _)]; exact FB _
  have Ftail (x) (hx : m ≤ x) : F x = 0 := by
    have eq : {y | x < g y} = ∅ := eq_empty_iff_forall_not_mem.mpr fun y hy => (not_lt_of_ge ((hc y).trans hx)) hy
    simp [F,eq]
  let M := max m t
  have hMt : t ≤ M := le_max_right .. 
  have hMp : 0 < M := ht.trans_le hMt
  have tail : (∫ x in Ioi M, F x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun x hx => Ftail _ ((le_max_left ..).trans hx.le))]
    simp
  have Itail : IntegrableOn F (Ioi M) := integrableOn_zero.congr_fun (fun x hx => (Ftail _ ((le_max_left ..).trans hx.le)).symm) measurableSet_Ioi
  have U : Ioc (0:ℝ) M ∪ Ioi M = Ioi 0 := Ioc_union_Ioi_eq_Ioi hMp.le
  have D : Disjoint (Ioc (0:ℝ) M) (Ioi M) := disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have Fhigh (x : ℝ) (hx : x ∈ Ioc t M) : F x ≤ x^(-2:ℝ)+γ*x⁻¹ := by
    have h : F x ≤ μ.real {y | x < g y} := by
      dsimp only [F,ν]; rw [measureReal_restrict_apply (measurableSet_lt measurable_const hg)]
      exact measureReal_mono inter_subset_left
    apply (h.trans (hlevel x hx.1.le)).trans_eq
    rw [Real.rpow_neg (ht.trans hx.1).le,← Real.rpow_natCast x 2]; ring
  have Int₂ : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi t) := integrableOn_Ioi_rpow_of_lt (by norm_num) ht
  have i₂ := Int₂.mono_set (Ioc_subset_Ioi_self (a := t) (b := M))
  have i₁ : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc t M) :=
    (continuousOn_inv₀.mono (fun x hx => (ht.trans_le hx.1).ne' : Icc t M ⊆ {0}ᶜ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have quad : (∫ x in Ioc t M, x^(-2:ℝ)) ≤ 1/t := by
    apply (setIntegral_mono_set Int₂ (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => Real.rpow_nonneg (ht.trans hx).le _))
      (ae_of_all _ (Ioc_subset_Ioi_self (a := t) (b := M)))).trans_eq
    rw [integral_Ioi_rpow_of_lt (by norm_num) ht]
    norm_num [one_div]
    exact Real.rpow_neg_one _
  have lg : log (M/t) ≤ max 0 (log (m/t)) := by
    by_cases h : t ≤ m
    · rw [show M=m from max_eq_left h]; exact le_max_right .. 
    · simp [M,max_eq_right (le_of_not_ge h),ht.ne']
  change (∫ y, g y ∂ν) ≤ _
  rw [hi.integral_eq_integral_meas_lt (ae_of_all _ h0)]
  change (∫ x in Ioi (0:ℝ), F x) ≤ _
  rw [← U,setIntegral_union D measurableSet_Ioi (FI _ _) Itail,tail,add_zero,
    ← Ioc_union_Ioc_eq_Ioc ht.le hMt,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl t)) measurableSet_Ioc (FI _ _) (FI _ _)]
  have low := setIntegral_mono_on (FI 0 t) (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc (fun x _ => FB x)
  have high := setIntegral_mono_on (FI t M) (i₂.add (i₁.const_mul γ)) measurableSet_Ioc Fhigh
  simp only [Pi.add_apply] at high
  have heq : (∫ x in Ioc t M, x⁻¹) = log (M/t) := by rw [← intervalIntegral.integral_of_le hMt,integral_inv_of_pos ht hMp]
  rw [integral_add i₂ (i₁.const_mul γ),integral_const_mul,heq] at high
  simp [ht.le,smul_eq_mul] at low
  linarith only [low,high,quad,mul_le_mul_of_nonneg_left lg hγ]

end Littlewood
