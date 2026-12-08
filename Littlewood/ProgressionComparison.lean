module

public import Littlewood.Spectrum
public import Littlewood.ShiftVariance

@[expose] public section

/-! The physical-space comparison in Proposition 2.27. The Fourier norm
is integrated on a measurable set of small Haar mass. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

def progressionSpectrum (P : ProgressionSum) := trigPoly (domain ∅ P) (fun j => ((value P j:ℤ):ℂ))

theorem progression_spectral_error (A : Finset ℤ) (P : ProgressionSum) :
    (∫ x, ‖positiveSum A x - progressionSpectrum P x‖^2 ∂torusHaar) = (errorEnergy A P:ℝ) := by
  classical
  let U := domain A P
  have hA : A ⊆ U := by intro j hj; simp [U,domain,hj]
  have hP : domain ∅ P ⊆ U := by simp [U,domain]
  have ha (x : Torus) : positiveSum A x = ∑ j ∈ U, ((indicator A j:ℤ):ℂ)*fourier j x := by
    rw [positiveSum,trigPoly_apply]
    calc
      _ = ∑ j ∈ A, ((indicator A j:ℤ):ℂ)*fourier j x := sum_congr rfl (fun j hj => by simp [indicator,hj])
      _ = _ := sum_subset hA (fun j _ hj => by simp [indicator,hj])
  have hp (x : Torus) : progressionSpectrum P x = ∑ j ∈ U, ((value P j:ℤ):ℂ)*fourier j x := by
    rw [progressionSpectrum,trigPoly_apply]; apply sum_subset hP
    intro j _ hj
    have hval := value_eq_zero_outside P j (by simpa [domain] using hj)
    simp [hval]
  have eq (x : Torus) : positiveSum A x - progressionSpectrum P x =
      trigPoly U (fun j => ((indicator A j - value P j : ℤ):ℂ)) x := by
    simp only [ha,hp,trigPoly_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
  simp_rw [eq]; rw [finite_parseval]
  simp only [errorEnergy,Int.cast_sum,Int.cast_pow,norm_int_complex_sq,U]

theorem mass_positiveSum (A : Finset ℤ) :
    (∫ x, ‖positiveSum A x‖ ∂torusHaar) = fourierL1 A := by
  rw [fundamental_integral]; simp only [positiveSum_real,Complex.norm_conj,fourierL1]

private theorem norm_mass_control {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (V : Set Torus)
    {t K : ℝ} (ht : 0 < t) (hV : torusHaar.real V ≤ K/t) (hE : (∫ x, ‖f x‖^2 ∂torusHaar) ≤ t) :
    (∫ x in V, ‖f x‖ ∂torusHaar) ≤ Real.sqrt K := by
  let μ := torusHaar.restrict V
  have h : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa [μ] using hf.restrict (s := V)
  have cs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (μ := μ) (p := ENNReal.ofReal (2:ℝ)) (1:ℂ)) h
  simp only [norm_one,one_mul,Real.one_rpow,integral_const,smul_eq_mul,mul_one,← Real.sqrt_eq_rpow,Real.rpow_two,one_pow] at cs
  apply cs.trans
  rw [← Real.sqrt_mul measureReal_nonneg]
  apply Real.sqrt_le_sqrt
  dsimp only [μ]
  rw [MeasureTheory.measureReal_restrict_apply_univ]
  apply (mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hf.integrable_norm_pow (p := 2) (by decide))
    (ae_of_all _ fun _ => sq_nonneg _)).trans hE) measureReal_nonneg).trans
  exact (le_div_iff₀ ht).mp hV

/-- Both L² errors allowed in Proposition 2.27 cost a total of at most
2√K in a window of measure ≤ K/t. The function f can be arbitrary L². -/
theorem progression_window_comparison (A : Finset ℤ) (P : ProgressionSum) (V : Set Torus)
    (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) {t K : ℝ} (ht : 0 < t)
    (hV : torusHaar.real V ≤ K/t) (hP : (errorEnergy A P:ℝ) ≤ t)
    (hA : (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t) :
    (∫ x in V, ‖progressionSpectrum P x‖ ∂torusHaar)-2*Real.sqrt K ≤ ∫ x, ‖f x‖ ∂torusHaar := by
  have hpos : MemLp (positiveSum A) 2 torusHaar := (positiveSum A).continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)
  have hprog : MemLp (progressionSpectrum P) 2 torusHaar := (progressionSpectrum P).continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)
  let g (x : Torus) := positiveSum A x-progressionSpectrum P x
  let u (x : Torus) := positiveSum A x-f x
  have hg : MemLp g 2 torusHaar := hpos.sub hprog
  have hu : MemLp u 2 torusHaar := hpos.sub hf
  have hG := norm_mass_control (K := K) hg V ht hV ((progression_spectral_error A P).le.trans hP)
  have hU := norm_mass_control (K := K) hu V ht hV hA
  have point (x : Torus) : ‖progressionSpectrum P x‖ ≤ ‖f x‖+‖u x‖+‖g x‖ := by
    rw [show progressionSpectrum P x = (f x+u x)-g x by dsimp [u,g]; ring]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hh := integral_mono (μ := torusHaar.restrict V) (hprog.integrable (by norm_num)).norm.integrableOn
    ((((hf.integrable (by norm_num)).norm.add (hu.integrable (by norm_num)).norm).add (hg.integrable (by norm_num)).norm).integrableOn)
    point
  simp only [Pi.add_apply] at hh
  rw [integral_add,integral_add] at hh
  · linarith only [hh,hU,hG,setIntegral_le_integral (hf.integrable (by norm_num)).norm (ae_of_all _ fun _ => norm_nonneg _ ) (s := V)]
  all_goals first
    | exact (hf.integrable (by norm_num)).norm.integrableOn
    | exact (hu.integrable (by norm_num)).norm.integrableOn
    | exact (hg.integrable (by norm_num)).norm.integrableOn
    | exact ((hf.integrable (by norm_num)).norm.add (hu.integrable (by norm_num)).norm).integrableOn

end Littlewood
