module

public import Littlewood.LocalLittlewood

@[expose] public section

/-! The final heavy-class selection in Lemma 3.14. The error on the
assigned frequencies is summed across classes before estimating it. -/
noncomputable section
open MeasureTheory Real
namespace Littlewood

theorem fourierCoeff_le_l1 (f : Torus → ℂ) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ∫ x, ‖f x‖ ∂torusHaar := by
  change ‖∫ x, fourier (-n) x * f x ∂torusHaar‖ ≤ _
  simpa only [norm_mul,norm_character,one_mul] using
    norm_integral_le_integral_norm (μ := torusHaar) (fun x => fourier (-n) x * f x)

theorem one_le_norm_int {v : ℤ} (hv : v ≠ 0) : 1 ≤ ‖(v:ℂ)‖ := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast (show 1 ≤ |v| by have := abs_pos.mpr hv; omega)

private theorem small_class_error (f : Torus → ℂ) (b : ℤ → ℤ) (n : ℤ)
    (h : (∫ x, ‖f x‖ ∂torusHaar) < 1/2) :
    (b n:ℝ)^2 ≤ 4*‖fourierCoeff f n - (b n:ℂ)‖^2 := by
  by_cases hz : b n = 0
  · simp [hz]
  have h₁ := one_le_norm_int hz
  have h₂ := (fourierCoeff_le_l1 f n).trans_lt h
  have h₃ : ‖(b n:ℂ)‖ ≤ ‖fourierCoeff f n-(b n:ℂ)‖+‖fourierCoeff f n‖ := by
    calc
      _ = ‖((b n:ℂ)-fourierCoeff f n)+fourierCoeff f n‖ := by rw [sub_add_cancel]
      _ ≤ _ := by simpa only [norm_sub_rev (b n:ℂ) (fourierCoeff f n)] using norm_add_le ((b n:ℂ)-fourierCoeff f n) (fourierCoeff f n)
  rw [← norm_int_complex_sq]
  have h₄ : ‖(b n:ℂ)‖ ≤ 2*‖fourierCoeff f n-(b n:ℂ)‖ := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h₄ 2).trans_eq (by ring)

/-- Given both estimates of Lemma 3.13, the assigned energy cannot
all belong to classes of small L¹ mass. No bound on the number of
classes enters the constants. -/
theorem heavy_class_of_prefix_estimates {ι : Type*} (I : Finset ι)
    (f : ι → Torus → ℂ) (b : ι → ℤ → ℤ) (X : ι → Finset ℤ) (m : ℤ)
    {α D L t l : ℝ} (hα : 0 ≤ α) (hl : 1 ≤ l)
    (hf : ∀ i ∈ I, MemLp (f i) 2 torusHaar)
    (hfit : ∀ i ∈ I, PrefixFit (f i) (b i) m α)
    (herr : (∑ i ∈ I, ∑ n ∈ freqPrefix (X i) m, ‖fourierCoeff (f i) n-(b i n:ℂ)‖^2) ≤ D)
    (henergy : t ≤ ∑ i ∈ I, prefixEnergy (X i) (b i) m)
    (hmass : (∑ i ∈ I, ∫ x, ‖f i x‖ ∂torusHaar) ≤ L)
    (hbudget : 4*D+128*l*(1+α)*L < t) :
    ∃ i ∈ I, (1/(64*π))*log l ≤ ∫ x, ‖f i x‖ ∂torusHaar := by
  classical
  by_contra! hn
  let e i := ∑ n ∈ freqPrefix (X i) m, ‖fourierCoeff (f i) n-(b i n:ℂ)‖^2
  let a i := ∫ x, ‖f i x‖ ∂torusHaar
  have hl₀ : 0 ≤ l := by linarith
  have hfactor : 0 ≤ 128*l*(1+α) := by positivity
  have hi (i) (hi : i ∈ I) :
      prefixEnergy (X i) (b i) m ≤ 4*e i + 128*l*(1+α)*a i := by
    have ha : 0 ≤ a i := integral_nonneg (fun _ => norm_nonneg _)
    have he : 0 ≤ e i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hsmall : a i < 1/2
    · have hz := Finset.sum_le_sum (s := freqPrefix (X i) m) (fun n _ => small_class_error (f i) (b i) n hsmall)
      rw [← Finset.mul_sum] at hz
      exact hz.trans (le_add_of_nonneg_right (mul_nonneg hfactor ha))
    · have hbelow : prefixEnergy (X i) (b i) m < l*(64*(1+α)) := by
        by_contra! hbig
        have hpos : 0 < 64*(1+α) := by positivity
        have hh := local_littlewood_lower (hf i hi) (b i) m (X i) (hfit i hi)
          ((le_mul_of_one_le_left hpos.le hl).trans hbig)
        have hg := Real.log_le_log (by linarith : 0 < l) ((le_div_iff₀ hpos).mpr hbig)
        exact (not_le_of_gt (hn i hi)) ((mul_le_mul_of_nonneg_left hg (by positivity)).trans hh)
      have hb := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hfactor
      nlinarith only [hbelow,hb,he]
  have hall := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hall
  exact (not_lt_of_ge ((henergy.trans hall).trans (add_le_add
    (mul_le_mul_of_nonneg_left herr (by norm_num)) (mul_le_mul_of_nonneg_left hmass hfactor)))) hbudget

/-- Sufficient explicit choices in the order l first, t second, when
the two squared-error bounds are at most C t/l² and the mass at most K log l. -/
theorem heavy_class_budget {C K l t α D L : ℝ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    (ht : 0 < t) (hα : 0 ≤ α) (hD : D*l^2 ≤ C*t) (he : α*l^2 ≤ C*t)
    (hL : L ≤ K*log l) (hl₁ : 16*C ≤ l^2) (hl₂ : 512*C*K*log l ≤ l)
    (ht₂ : 512*K*l*log l ≤ t) : 4*D+128*l*(1+α)*L < t := by
  have hp : 0 < l := by linarith
  have hg := Real.log_nonneg hl
  have h₁ : 16*D ≤ t := by
    apply le_of_mul_le_mul_right (a := l^2) _ (by positivity)
    nlinarith only [hD,mul_le_mul_of_nonneg_right hl₁ ht.le]
  have h₂ : 512*l*α*(K*log l) ≤ t := by
    apply le_of_mul_le_mul_right (a := l) _ hp
    nlinarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hK hg),
      mul_le_mul_of_nonneg_right hl₂ ht.le]
  have h₃ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 128*l*(1+α) by positivity)
  nlinarith only [h₁,h₂,h₃,ht₂,ht]

end Littlewood
