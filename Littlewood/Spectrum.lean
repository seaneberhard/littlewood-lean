module

public import Littlewood.OneSided
public import Littlewood.Bands

@[expose] public section

/-! Link the integer differences, the exponential sum on a real fundamental
domain, and normalized Haar measure on the torus. -/
noncomputable section
open MeasureTheory Set Complex Real AddCircle
namespace Littlewood

def positiveSum (A : Finset ℤ) := trigPoly A (fun _ => 1)

theorem positiveSum_real (A : Finset ℤ) (x : ℝ) :
    positiveSum A (x : Torus) = (starRingEnd ℂ) (fourierSum A x) := by
  simp only [positiveSum,trigPoly_apply,one_mul,fourierSum,map_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1; push_cast; simp [map_mul]; rw [show (starRingEnd ℂ) (2:ℂ) = 2 by rw [← one_add_one_eq_two, map_add, map_one]]; ring

theorem fundamental_integral (f : Torus → ℝ) :
    (∫ x, f x ∂torusHaar) = ∫ x in Ioc (0:ℝ) 1, f (x:Torus) := by
  have hm : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hm,← AddCircle.intervalIntegral_preimage 1 0,zero_add,intervalIntegral.integral_of_le zero_le_one]

theorem density_circle (A : Finset ℤ) (s : ℝ) :
    (∫ x, kernel ‖positiveSum A x‖ s ∂torusHaar) = density A s := by
  rw [fundamental_integral]; simp only [positiveSum_real,Complex.norm_conj]; rfl

theorem mass_circle (A : Finset ℤ) (s : ℝ) :
    scaleMass torusHaar (positiveSum A) s = s*density A s := by
  rw [scaleMass,density_circle]

def diffFrequencies (A : Finset ℤ) : List ℤ → Finset ℤ
  | [] => A
  | h::H => diffFrequencies A H ∪ (diffFrequencies A H).image (fun n => n+h)

theorem diff_zero_outside (A : Finset ℤ) (H : List ℤ) {n : ℤ} (hn : n ∉ diffFrequencies A H) :
    differences H (indicator A) n = 0 := by
  induction H generalizing n with
  | nil => simp [differences,indicator,show n ∉ A from hn]
  | cons h H ih =>
    have h₁ : n ∉ diffFrequencies A H := fun hx => hn (Finset.mem_union_left _ hx)
    have h₂ : n-h ∉ diffFrequencies A H := fun hx =>
      hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-h,hx,by simp⟩))
    simp [differences,difference,ih h₁,ih h₂]

theorem positiveSum_differences (A : Finset ℤ) (H : List ℤ) (x : Torus) :
    multiplier H x*positiveSum A x =
      trigPoly (diffFrequencies A H) (fun n => ((differences H (indicator A) n : ℤ):ℂ)) x := by
  let f := multiplier H * positiveSum A
  have hf : Integrable (positiveSum A : Torus → ℂ) torusHaar :=
    (positiveSum A).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have coeff (n : ℤ) : fourierCoeff (f : Torus → ℂ) n = ((differences H (indicator A) n : ℤ):ℂ) := by
    change fourierCoeff (fun x => multiplier H x * positiveSum A x) n = _
    rw [coeff_differences H hf]
    induction H generalizing n with
    | nil => simp [differences,positiveSum,coeff_trigPoly,indicator]
    | cons h H ih => simp only [differences,difference,ih,Int.cast_sub]
  have hout (n) (hn : n ∉ diffFrequencies A H) : fourierCoeff (f : Torus → ℂ) n = 0 := by
    rw [coeff,diff_zero_outside A H hn,Int.cast_zero]
  have hsum := has_pointwise_sum_fourier_series_of_summable (summable_of_ne_finset_zero hout) x
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := diffFrequencies A H)
    (f := fun n => fourierCoeff (f : Torus → ℂ) n • fourier n x)
    (fun n hn => by rw [hout n hn,zero_smul])
  simpa only [trigPoly_apply,coeff,f,ContinuousMap.mul_apply,smul_eq_mul] using hsum.unique hfin

end Littlewood
