module

public import Littlewood.Differences

@[expose] public section

/-! One-sided Fourier multiplication in Lemma 3.5. The error is controlled
by the integer energy below the frequency cutoff, regardless of the spectrum
above it. -/
noncomputable section
open MeasureTheory
namespace Littlewood

def freqPrefix (S : Finset ℤ) (m : ℤ) := S.filter (· ≤ m)

def prefixEnergy (S : Finset ℤ) (b : ℤ → ℤ) (m : ℤ) : ℝ :=
  ∑ i ∈ freqPrefix S m, (b i : ℝ)^2

theorem oneSided_error (S X : Finset ℤ) (b : ℤ → ℤ) (m : ℤ) (hX : ∀ i ∈ X, i ≤ m)
    {u : Torus → ℂ} (hu : MemLp u 2 torusHaar)
    (hspec : ∀ i : ℤ, i < 0 → fourierCoeff u i = 0) :
    ∑ n ∈ X, ‖fourierCoeff (fun x => u x*trigPoly S (fun i => (b i:ℂ)) x) n -
      (if n ∈ S then (b n:ℂ) else 0)‖^2 ≤
      (prefixEnergy S b m)^2 * ∫ x, ‖u x-1‖^2 ∂torusHaar := by
  let J := freqPrefix S m
  let F := trigPoly J (fun i => (b i:ℂ))
  let G (x : Torus) := (u x-1)*F x
  let E := prefixEnergy S b m
  have he0 : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm (x : Torus) : ‖F x‖ ≤ E := by
    rw [show F = _ from rfl,trigPoly_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_character,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    have hi : |b i| ≤ (b i)^2 := by
      rcases le_or_gt 0 (b i) with h | h
      · rw [abs_of_nonneg h]; by_cases hz : b i = 0
        · simp [hz]
        · nlinarith [mul_nonneg h (show 0 ≤ b i-1 by omega)]
      · rw [abs_of_neg h]; nlinarith [mul_nonneg (show 0 ≤ -(b i) by omega) (show 0 ≤ -(b i)-1 by omega)]
    exact_mod_cast hi
  have hδ : MemLp (fun x => u x-1) 2 torusHaar := hu.sub (memLp_const (1:ℂ))
  have hG : MemLp G 2 torusHaar := hδ.of_le_mul
    (hδ.aestronglyMeasurable.mul F.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      change ‖(u x-1)*F x‖ ≤ E*‖u x-1‖
      rw [norm_mul,mul_comm E]; exact mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _))
  have huF : Integrable (fun x => u x*F x) torusHaar := by
    simpa only [mul_comm] using (hu.integrable (by norm_num)).bdd_mul
      F.continuous.aestronglyMeasurable (ae_of_all _ hnorm)
  have hFi : Integrable (⇑F) torusHaar := F.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have heq (n) (hn : n ≤ m) : fourierCoeff G n =
      fourierCoeff (fun x => u x*trigPoly S (fun i => (b i:ℂ)) x) n -
        (if n ∈ S then (b n:ℂ) else 0) := by
    have hG' : G = fun x => u x*F x-F x := by funext x; dsimp [G]; ring
    rw [hG',coeff_sub huF hFi,coeff_trigPoly_mul _ _ (hu.integrable (by norm_num)),
      show F = trigPoly J _ from rfl,coeff_trigPoly_mul _ _ (hu.integrable (by norm_num)),coeff_trigPoly]
    have hJ : n ∈ J ↔ n ∈ S := by simp [J,freqPrefix,hn]
    rw [if_congr hJ rfl rfl]
    congr 1
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hout
    have him : m < i := by simpa [J,freqPrefix,hi] using hout
    rw [hspec (n-i) (by omega),mul_zero]
  calc
    _ = ∑ n ∈ X, ‖fourierCoeff G n‖^2 := Finset.sum_congr rfl fun n hn => by rw [heq n (hX n hn)]
    _ ≤ ∫ x, ‖G x‖^2 ∂torusHaar := bessel_finite _ hG
    _ ≤ ∫ x, E^2*‖u x-1‖^2 ∂torusHaar := by
      apply integral_mono (hG.integrable_norm_pow (p := 2) (by decide))
        ((hδ.integrable_norm_pow (p := 2) (by decide)).const_mul _)
      intro x
      dsimp only [G]; rw [norm_mul,mul_pow,mul_comm (E^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2) (sq_nonneg _)
    _ = _ := integral_const_mul _ _

end Littlewood
