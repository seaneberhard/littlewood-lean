module

public import Littlewood.Differences
public import Mathlib.Analysis.Convolution

@[expose] public section

/-! Fourier fourth moments and additive energy on the normalized torus. -/
noncomputable section
open MeasureTheory AddCircle Set
namespace Littlewood

def torusConv (f g : Torus → ℂ) := convolution f g (ContinuousLinearMap.mul ℂ ℂ) torusHaar

private theorem fourier_at_add (n : ℤ) (x y : Torus) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

theorem coeff_torusConv {f g : Torus → ℂ} (hf : Integrable f torusHaar) (hg : Integrable g torusHaar)
    (n : ℤ) : fourierCoeff (torusConv f g) n = fourierCoeff f n * fourierCoeff g n := by
  let χ := fourier (T := (1:ℝ)) (-n)
  have modInt (F : Torus → ℂ) (h : Integrable F torusHaar) : Integrable (fun x => χ x*F x) torusHaar :=
    h.bdd_mul χ.continuous.aestronglyMeasurable (ae_of_all _ fun x => (norm_character _ x).le)
  have hmul (x y : Torus) : χ x = χ y*χ (x-y) := by
    rw [← fourier_at_add]; congr 1; abel
  have heq (x : Torus) : χ x * torusConv f g x =
      torusConv (fun y => χ y*f y) (fun y => χ y*g y) x := by
    change χ x*(∫ y, f y*g (x-y) ∂torusHaar) = ∫ y, χ y*f y*(χ (x-y)*g (x-y)) ∂torusHaar
    rw [← integral_const_mul]; apply integral_congr_ae; apply ae_of_all
    intro y; rw [hmul x y]; ring
  change (∫ x, χ x*torusConv f g x ∂torusHaar) = (∫ x, χ x*f x ∂torusHaar)*(∫ x, χ x*g x ∂torusHaar)
  simp_rw [heq]
  exact integral_convolution _ (modInt f hf) (modInt g hg)

def fourthMoment (f : Torus → ℂ) : ℝ := ∑' n : ℤ, ‖fourierCoeff f n‖^4

def setConv (S : Set Torus) : Torus → ℝ :=
  convolution (S.indicator (fun _ => (1:ℝ))) (S.indicator (fun _ => (1:ℝ))) (ContinuousLinearMap.mul ℝ ℝ) torusHaar

def additiveEnergy (S : Set Torus) : ℝ := ∫ x, setConv S x ^ 2 ∂torusHaar

theorem setConv_overlap {S : Set Torus} (hS : MeasurableSet S) (x : Torus) :
    setConv S x = torusHaar.real {y | y ∈ S ∧ x-y ∈ S} := by
  let D := {y | y ∈ S ∧ x-y ∈ S}
  have hD : MeasurableSet D := hS.inter (hS.preimage (measurable_const.sub measurable_id))
  have he (y : Torus) : S.indicator (fun _ => (1:ℝ)) y*S.indicator (fun _ => (1:ℝ)) (x-y) =
      D.indicator (fun _ => 1) y := by
    by_cases hy : y ∈ S <;> by_cases hx : x-y ∈ S <;> simp [D,hy,hx]
  change (∫ y, S.indicator (fun _ => (1:ℝ)) y*S.indicator (fun _ => (1:ℝ)) (x-y) ∂torusHaar) = _
  simp_rw [he]; rw [integral_indicator_const _ hD]; simp [D]

theorem setConv_memLp {S : Set Torus} (hS : MeasurableSet S) : MemLp (setConv S) 2 torusHaar := by
  have hi := (integrable_const (μ := torusHaar) (1:ℝ)).indicator hS
  apply MemLp.of_bound (hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi).aestronglyMeasurable 1
  apply ae_of_all; intro x
  change ‖setConv S x‖ ≤ 1
  rw [setConv_overlap hS,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (μ := torusHaar) (subset_univ _)).trans_eq probReal_univ

theorem fourthMoment_le_energy {f : Torus → ℂ} {S : Set Torus} {L : ℝ} (hL : 0 ≤ L)
    (hS : MeasurableSet S) (hsupp : Function.support f ⊆ S) (hbound : ∀ x, ‖f x‖ ≤ L)
    (hf : Integrable f torusHaar) : fourthMoment f ≤ L^4*additiveEnergy S := by
  let F := torusConv f f
  have hnorm (x : Torus) : ‖F x‖ ≤ L^2 * setConv S x := by
    let D := {y | y ∈ S ∧ x-y ∈ S}
    have hD : MeasurableSet D := hS.inter (hS.preimage (measurable_const.sub measurable_id))
    have hpoint (y : Torus) : ‖f y*f (x-y)‖ ≤ D.indicator (fun _ => L^2) y := by
      by_cases h : y ∈ D
      · rw [indicator_of_mem h,norm_mul,sq]; exact mul_le_mul (hbound y) (hbound _) (norm_nonneg _) hL
      · rw [indicator_of_notMem h]
        by_cases hy : y ∈ S
        · have hxy : x-y ∉ S := fun hxy => h ⟨hy,hxy⟩
          have hz : f (x-y) = 0 := not_ne_iff.mp (fun hx => hxy (hsupp hx))
          simp [hz]
        · have hz : f y = 0 := not_ne_iff.mp (fun hx => hy (hsupp hx))
          simp [hz]
    calc
      _ ≤ ∫ y, ‖f y*f (x-y)‖ ∂torusHaar := norm_integral_le_integral_norm _
      _ ≤ ∫ y, D.indicator (fun _ => L^2) y ∂torusHaar :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_const _).indicator hD) (ae_of_all _ hpoint)
      _ = _ := by rw [integral_indicator_const _ hD,setConv_overlap hS,smul_eq_mul,mul_comm]
  have hsL := setConv_memLp hS
  have hF : MemLp F 2 torusHaar := hsL.of_le_mul
    ((hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf).aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ setConv S x by rw [setConv_overlap hS]; positivity)] using hnorm x)
  have hcoef (n : ℤ) : fourierCoeff (⇑(hF.toLp F)) n = fourierCoeff F n :=
    integral_congr_ae (hF.coeFn_toLp.mono fun _ he => by simp [he])
  have he (n : ℤ) : ‖fourierCoeff (⇑(hF.toLp F)) n‖^2 = ‖fourierCoeff f n‖^4 := by
    rw [hcoef,show F = torusConv f f from rfl,coeff_torusConv hf hf,norm_mul]; ring
  calc
    _ = ∫ x, ‖F x‖^2 ∂torusHaar := by
      have hparse := tsum_sq_fourierCoeff (hF.toLp F)
      simp_rw [he] at hparse
      exact hparse.trans (integral_congr_ae (hF.coeFn_toLp.mono fun _ e => by simp [e]))
    _ ≤ ∫ x, L^4 * (setConv S x)^2 ∂torusHaar := by
      apply integral_mono (hF.integrable_norm_pow (p := 2) (by decide)) (by simpa only [Real.norm_eq_abs,sq_abs] using (hsL.integrable_norm_pow (p := 2) (by decide)).const_mul (L^4))
      intro x
      exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2).trans_eq (by ring)
    _ = _ := integral_const_mul _ _

end Littlewood
