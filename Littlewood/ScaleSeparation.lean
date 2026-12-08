module

public import Littlewood.Scale
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The logarithmic-scale error integral at the end of Lemma 2.25. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

def separationPenalty (d x : ℝ) := sqrt (min (x/d) (d/x))/x

private theorem unit_penalty_integral : (∫ x in Ioi (0:ℝ), separationPenalty 1 x) = 4 := by
  let f := separationPenalty 1
  have left (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : f x = x^(-(1/2):ℝ) := by
    have h : x ≤ 1/x := (le_div_iff₀ hx.1).mpr (by nlinarith only [mul_le_mul hx.2 hx.2 hx.1.le zero_le_one])
    simp only [f,separationPenalty,div_one,min_eq_left h,sqrt_eq_rpow]
    rw [show -(1/2:ℝ) = 1/2-1 by norm_num,Real.rpow_sub_one hx.1.ne']
  have right (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : f x = x^(-(3/2):ℝ) := by
    change 1 < x at hx
    have hp : 0 < x := zero_lt_one.trans hx
    have h : 1/x ≤ x := (div_le_iff₀ hp).mpr (by nlinarith only [mul_le_mul hx.le hx.le zero_le_one hp.le])
    change sqrt (min (x/1) (1/x))/x = _
    rw [div_one,min_eq_right h,sqrt_eq_rpow,one_div x,Real.inv_rpow hp.le,← Real.rpow_neg hp.le]
    rw [show -(3/2:ℝ) = -(1/2)-1 by norm_num,Real.rpow_sub_one hp.ne']
  have hleft : (∫ x in Ioc (0:ℝ) 1, f x) = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc left,← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hright : (∫ x in Ioi (1:ℝ), f x) = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi right,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have hl : IntegrableOn f (Ioc (0:ℝ) 1) := Integrable.of_integral_ne_zero (hleft.trans_ne (by norm_num))
  have hr : IntegrableOn f (Ioi (1:ℝ)) := Integrable.of_integral_ne_zero (hright.trans_ne (by norm_num))
  have union : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext x; simp
  change (∫ x in Ioi (0:ℝ), f x)=4
  have disj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy
  rw [← union,setIntegral_union disj measurableSet_Ioi hl hr,hleft,hright]
  norm_num

/-- Every endpoint distance contributes exactly 4, independently of
the distance. Thus deleting any finite list of bad logarithmic scales
has a total error bounded solely by its length. -/
theorem separation_penalty_integral {d : ℝ} (hd : 0 < d) :
    (∫ x in Ioi (0:ℝ), separationPenalty d x) = 4 := by
  have eq : (fun x => separationPenalty 1 (d⁻¹*x)) = fun x => d*separationPenalty d x := by
    funext x; dsimp [separationPenalty]; rw [div_one,one_div,mul_inv_rev,inv_inv]
    rw [show d⁻¹*x=x/d by ring,show x⁻¹*d=d/x by ring]
    field_simp
  have H := integral_comp_mul_left_Ioi (separationPenalty 1) 0 (inv_pos.mpr hd)
  rw [eq,integral_const_mul,mul_zero,unit_penalty_integral,inv_inv,smul_eq_mul] at H
  exact (mul_left_cancel₀ hd.ne' H)

theorem integral_separation_errors {ι : Type*} (I : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ I, 0 < d i)
    (W : Set ℝ) (hW : W ⊆ Ioi (0:ℝ)) :
    (∫ x in W, ∑ i ∈ I, separationPenalty (d i) x) ≤ 4*(I.card:ℝ) := by
  have hi (i) (h : i ∈ I) : IntegrableOn (separationPenalty (d i)) (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero ((separation_penalty_integral (hd i h)).trans_ne (by norm_num))
  have hs := integrable_finsetSum I hi
  apply (setIntegral_mono_set hs (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx =>
    Finset.sum_nonneg (fun i _ => div_nonneg (sqrt_nonneg _) hx.le))) (ae_of_all _ hW)).trans_eq
  rw [integral_finsetSum I hi]
  simp only [Finset.sum_congr rfl (fun i h => separation_penalty_integral (hd i h)),Finset.sum_const,nsmul_eq_mul,mul_comm]

end Littlewood
