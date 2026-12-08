module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Superadditivity of the geometric mean (Proposition 2.31(a)).
The zero branch includes both positive-mass zero sets and divergence of
the negative logarithmic part, as in the extended-real definition. -/
noncomputable section
open Real MeasureTheory Filter Set
namespace Littlewood
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def finiteLog (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  (∀ᵐ x ∂μ,0<f x) ∧ Integrable (fun x => log (f x)) μ

def geometricMean (μ : Measure Ω) (f : Ω → ℝ) : ℝ := by
  classical exact if finiteLog μ f then exp (∫ x,log (f x) ∂μ) else 0

private theorem log_upper {a b : ℝ} (pos : 0<a+b) :
    log (a+b) ≤ log 2 + max (log a) 0 + max (log b) 0 := by
  let A := max (log a) 0
  let B := max (log b) 0
  have bound (x : ℝ) : x ≤ exp (max (log x) 0) := by
    by_cases hx : 0<x
    · exact (exp_log hx).symm.le.trans (exp_le_exp.mpr (le_max_left _ _))
    · exact (le_of_not_gt hx).trans (exp_pos _).le
  have ha : exp A ≤ exp (A+B) := exp_le_exp.mpr (le_add_of_nonneg_right (le_max_right ..))
  have hb : exp B ≤ exp (A+B) := exp_le_exp.mpr (le_add_of_nonneg_left (le_max_right ..))
  apply (log_le_iff_le_exp pos).mpr
  change a+b ≤ exp (log 2+A+B)
  rw [add_assoc,exp_add,exp_log (by norm_num : 0<(2:ℝ))]
  linarith only [(bound a).trans ha,(bound b).trans hb]

private theorem sum_finite {f g : Ω → ℝ} (hm : Measurable f) (gm : Measurable g)
    (gp : ∀ᵐ x ∂μ,0 ≤ g x)
    (hi : Integrable (fun x => max (log (f x)) 0) μ) (gi : Integrable (fun x => max (log (g x)) 0) μ)
    (hf : finiteLog μ f) :
    finiteLog μ (f+g) ∧ (∫ x,log (f x) ∂μ) ≤ ∫ x,log ((f+g) x) ∂μ := by
  have pos : ∀ᵐ x ∂μ,0<(f+g) x := by filter_upwards [hf.1,gp] with x h k using add_pos_of_pos_of_nonneg h k
  have lo : (fun x => log (f x)) ≤ᵐ[μ] fun x => log ((f+g) x) := by
    filter_upwards [hf.1,gp] with x h k using Real.log_le_log h (le_add_of_nonneg_right k)
  have it := integrable_of_le_of_le (Real.measurable_log.comp (hm.add gm)).aestronglyMeasurable lo
    (pos.mono fun x hx => log_upper hx) hf.2 (((integrable_const (log 2)).add hi).add gi)
  exact ⟨⟨pos,it⟩,integral_mono_ae hf.2 it lo⟩

theorem geometricMean_add {f g : Ω → ℝ} (hm : Measurable f) (gm : Measurable g)
    (fp : ∀ᵐ x ∂μ,0 ≤ f x) (gp : ∀ᵐ x ∂μ,0 ≤ g x)
    (hi : Integrable (fun x => max (log (f x)) 0) μ) (gi : Integrable (fun x => max (log (g x)) 0) μ) :
    geometricMean μ f+geometricMean μ g ≤ geometricMean μ (f+g) := by
  classical
  by_cases hf : finiteLog μ f
  · obtain ⟨hs,lower⟩ := sum_finite hm gm gp hi gi hf
    by_cases hg : finiteLog μ g
    · let A := exp (∫ x,log (f x) ∂μ)
      let B := exp (∫ x,log (g x) ∂μ)
      let a := A/(A+B)
      let b := B/(A+B)
      have ap : 0<A := exp_pos _
      have bp : 0<B := exp_pos _
      have sp := add_pos ap bp
      have ab : a+b=1 := by dsimp [a,b]; field_simp
      have wi : 0 ≤ a := (div_pos ap sp).le
      have wj : 0 ≤ b := (div_pos bp sp).le
      have cmp : (fun x => a*(log (f x)-log A)+b*(log (g x)-log B)) ≤ᵐ[μ]
          fun x => log ((f+g) x)-log (A+B) := by
        filter_upwards [hf.1,hg.1] with x px qx
        have sum : a*(f x/A)+b*(g x/B)=(f x+g x)/(A+B) := by dsimp only [a,b]; field_simp
        have j := strictConcaveOn_log_Ioi.concaveOn.2 (show f x/A ∈ Ioi 0 from div_pos px ap)
          (show g x/B ∈ Ioi 0 from div_pos qx bp) wi wj ab
        simpa only [smul_eq_mul,sum,log_div px.ne' ap.ne',log_div qx.ne' bp.ne',log_div (add_pos px qx).ne' sp.ne',Pi.add_apply] using j
      have fi := hf.2.sub (integrable_const (log A))
      have gj := hg.2.sub (integrable_const (log B))
      have m := integral_mono_ae ((fi.const_mul a).add (gj.const_mul b)) (hs.2.sub (integrable_const _)) cmp
      change (∫ x,a*(log (f x)-log A)+b*(log (g x)-log B) ∂μ) ≤ (∫ x,log ((f+g) x)-log (A+B) ∂μ) at m
      change Integrable (fun x => log (f x)-log A) μ at fi
      change Integrable (fun x => log (g x)-log B) μ at gj
      rw [integral_add (fi.const_mul a) (gj.const_mul b),integral_const_mul,integral_const_mul,
        integral_sub hf.2 (integrable_const _),integral_sub hg.2 (integrable_const _),integral_sub hs.2 (integrable_const _)] at m
      simp only [integral_const,probReal_univ,one_smul,A,B,log_exp,sub_self,mul_zero,add_zero] at m
      simpa [geometricMean,hf,hg,hs,A,B] using (log_le_iff_le_exp sp).mp (sub_nonneg.mp m)
    · simpa [geometricMean,hf,hg,hs] using exp_le_exp.mpr lower
  · by_cases hg : finiteLog μ g
    · obtain ⟨hs,lower⟩ := sum_finite gm hm fp gi hi hg
      rw [add_comm g f] at hs lower
      simpa [geometricMean,hf,hg,hs] using exp_le_exp.mpr lower
    · simp only [geometricMean,if_neg hf,if_neg hg,zero_add]
      split <;> positivity

end Littlewood
