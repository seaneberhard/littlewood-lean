module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The improper integral supplying the correction term in Lemma 4.15.
The tangent line to the reciprocal square integrates exactly against
the density proportional to t⁻⁴ on (2,∞). -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams

private theorem inverse_power_tail (n : ℕ) (hn : 1<n) :
    IntegrableOn (fun t : ℝ => 1/t^n) (Ioi 2) ∧
    (∫ t in Ioi (2:ℝ),1/t^n) = 2^(-(n:ℝ)+1)/((n:ℝ)-1) := by
  have neg : -(n:ℝ) < -1 := by
    have h : (1:ℝ)<n := by exact_mod_cast hn
    exact neg_lt_neg h
  have id : (fun t : ℝ => 1/t^n) =ᵐ[volume.restrict (Ioi (2:ℝ))] (fun t => t^(-(n:ℝ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (2:ℝ)) measurableSet_Ioi] with t ht
    rw [rpow_neg (by exact (by norm_num : (0:ℝ) ≤ 2).trans (le_of_lt ht)),rpow_natCast,one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt neg (by norm_num : (0:ℝ)<2)).congr id.symm,?_⟩
  rw [integral_congr_ae id,integral_Ioi_rpow_of_lt neg (by norm_num : (0:ℝ)<2)]
  rw [show -(n:ℝ)+1 = -((n:ℝ)-1) by ring,neg_div_neg_eq]

private theorem inverse_square_tangent {a x : ℝ} (ha : 0<a) (hx : 0<x) :
    3/a^2-2*x/a^3 ≤ 1/x^2 := by
  have eq : 3/a^2-2*x/a^3 = (3*a-2*x)/a^3 := by field_simp
  rw [eq,div_le_div_iff₀ (pow_pos ha _) (pow_pos hx _)]
  nlinarith only [mul_nonneg (sq_nonneg (x-a)) (show 0 ≤ 2*x+a by positivity)]

theorem tail_quartic_integrable {B μ : ℝ} (hB : 0<B) (hμ : 0 ≤ μ) :
    IntegrableOn (fun t : ℝ => μ^2/(2*t^4*(B+μ/t^2)^2)) (Ioi 2) := by
  let f (t : ℝ) := μ^2/(2*t^4*(B+μ/t^2)^2)
  obtain ⟨i4,_⟩ := inverse_power_tail 4 (by decide)
  have mf : Measurable f := by dsimp only [f]; fun_prop
  change Integrable f (volume.restrict (Ioi (2:ℝ)))
  refine Integrable.mono' (i4.const_mul (μ^2/(2*B^2))) mf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (2:ℝ)) measurableSet_Ioi] with t ht
  have hp : 0<t := (by norm_num : (0:ℝ)<2).trans ht
  have hx : B ≤ B+μ/t^2 := le_add_of_nonneg_right (by positivity)
  have fpos : 0 ≤ f t := by dsimp [f]; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg fpos]
  change μ^2/(2*t^4*(B+μ/t^2)^2) ≤ μ^2/(2*B^2)*(1/t^4)
  rw [show μ^2/(2*B^2)*(1/t^4) = μ^2/(2*t^4*B^2) by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hx 2) (by positivity))

/-- If M(t²+|G|²) ≤ t²(B+μ/t²), integrating the pointwise quartic
bound gives μ² / (48 (B+3μ/20)²). Here B = exp(J)-exp(2)μ/16. -/
theorem tail_quartic_bound {B μ : ℝ} (hB : 0<B) (hμ : 0 ≤ μ) :
    μ^2/(48*(B+3*μ/20)^2) ≤
      ∫ t in Ioi (2:ℝ), μ^2/(2*t^4*(B+μ/t^2)^2) := by
  let a := B+3*μ/20
  have ha : 0<a := by dsimp [a]; positivity
  let c := μ^2/2*(3/a^2-2*B/a^3)
  let d := μ^2/2*(2*μ/a^3)
  obtain ⟨i4,m4⟩ := inverse_power_tail 4 (by decide)
  obtain ⟨i6,m6⟩ := inverse_power_tail 6 (by decide)
  norm_num at m4 m6
  let f (t : ℝ) := μ^2/(2*t^4*(B+μ/t^2)^2)
  have integ : IntegrableOn f (Ioi 2) := tail_quartic_integrable hB hμ
  have lower : (fun t : ℝ => c*(1/t^4)-d*(1/t^6)) ≤ᵐ[volume.restrict (Ioi 2)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (2:ℝ)) measurableSet_Ioi] with t ht
    have hp : 0<t := (by norm_num : (0:ℝ)<2).trans ht
    have h := mul_le_mul_of_nonneg_left (inverse_square_tangent ha (x := B+μ/t^2) (by positivity))
      (show 0 ≤ μ^2/(2*t^4) by positivity)
    dsimp only [c,d,f]; convert h using 1
    · field_simp; ring
    · rw [div_mul_div_comm]; ring
  have M := integral_mono_ae ((i4.const_mul c).sub (i6.const_mul d)) integ lower
  change (∫ t in Ioi (2:ℝ),c*(1/t^4)-d*(1/t^6)) ≤ _ at M
  rw [integral_sub (i4.const_mul c) (i6.const_mul d),integral_const_mul,integral_const_mul] at M
  simp only [one_div,m4,m6] at M
  apply le_trans _ M
  dsimp only [c,d]
  change μ^2/(48*a^2) ≤ _
  apply le_of_eq
  field_simp [ha.ne']; dsimp only [a]; ring

end Littlewood.Diagrams
