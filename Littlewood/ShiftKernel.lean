module

public import Littlewood.AdditiveEnergy
public import Littlewood.HeavyClass
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-! Autocorrelation of a measurable torus set and its Fourier probability
law on the integer frequencies. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Littlewood

def overlapSet (V : Set Torus) (θ : Torus) := {y | y ∈ V ∧ y+θ ∈ V}

theorem overlapSet_measurable {V : Set Torus} (hV : MeasurableSet V) (θ : Torus) :
    MeasurableSet (overlapSet V θ) := hV.inter (hV.preimage (measurable_id.add measurable_const))

theorem overlapSet_even {V : Set Torus} (hV : MeasurableSet V) (θ : Torus) :
    torusHaar.real (overlapSet V (-θ)) = torusHaar.real (overlapSet V θ) := by
  have he : overlapSet V θ = (fun y : Torus => y+θ) ⁻¹' overlapSet V (-θ) := by
    ext y; simp [overlapSet,and_comm]
  rw [he,(measurePreserving_add_right torusHaar θ).measureReal_preimage (overlapSet_measurable hV _).nullMeasurableSet]

def setWave (V : Set Torus) : Torus → ℂ := V.indicator (fun _ => 1)

private theorem wave_shift_memLp {V : Set Torus} (hV : MeasurableSet V) (θ : Torus) :
    MemLp (fun y => setWave V (y+θ)) 2 torusHaar := by
  have h := (memLp_const (μ := torusHaar) (p := 2) (1:ℂ)).indicator hV.nullMeasurableSet
  exact h.comp_measurePreserving (measurePreserving_add_right torusHaar θ)

theorem fourierCoeff_translate (f : Torus → ℂ) (n : ℤ) (θ : Torus) :
    fourierCoeff (fun y => f (y+θ)) n = fourier n θ * fourierCoeff f n := by
  change (∫ y, fourier (-n) y*f (y+θ) ∂torusHaar) = fourier n θ * ∫ y, fourier (-n) y*f y ∂torusHaar
  rw [← integral_add_right_eq_self (μ := torusHaar) (fun y => fourier (-n) y*f y) θ,← integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro y
  have hchar : fourier (-n) (y+θ) = fourier (-n) y*fourier (-n) θ := by
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  dsimp only
  rw [hchar,show fourier n θ*(fourier (-n) y * fourier (-n) θ * f (y+θ)) =
    (fourier n θ*fourier (-n) θ)*(fourier (-n) y*f (y+θ)) by ring,← fourier_add]; simp

theorem hasSum_wave_autocorrelation {V : Set Torus} (hV : MeasurableSet V) (θ : Torus) :
    HasSum (fun n : ℤ => (‖fourierCoeff (setWave V) n‖^2:ℝ) • fourier n θ)
      (torusHaar.real (overlapSet V θ) : ℂ) := by
  let f := setWave V
  let g (y : Torus) := f (y+θ)
  have hf : MemLp f 2 torusHaar := (memLp_const (1:ℂ)).indicator hV.nullMeasurableSet
  have hg := wave_shift_memLp hV θ
  let F := hf.toLp f
  let G := hg.toLp g
  have H := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr F) (fourierBasis.repr G)
  rw [LinearIsometryEquiv.inner_map_map] at H
  have hval : ⟪F,G⟫_ℂ = (torusHaar.real (overlapSet V θ):ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ y, (overlapSet V θ).indicator (fun _ => (1:ℂ)) y ∂torusHaar := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with y hy hz
        change inner (𝕜 := ℂ) (F y) (G y) = _
        change F y = f y at hy
        change G y = g y at hz
        rw [hy,hz,RCLike.inner_apply]
        by_cases h₁ : y ∈ V <;> by_cases h₂ : y+θ ∈ V <;> simp [overlapSet,g,f,setWave,h₁,h₂]
      _ = _ := by rw [integral_indicator_const _ (overlapSet_measurable hV _)]; simp
  rw [hval] at H
  convert H using 1
  funext n; symm
  rw [fourierBasis_repr,fourierBasis_repr,coeff_ae hf.coeFn_toLp,coeff_ae hg.coeFn_toLp,fourierCoeff_translate,RCLike.inner_apply,
    Complex.real_smul,Complex.ofReal_pow,← Complex.ofReal_pow,Complex.sq_norm]
  rw [← Complex.mul_conj]; ring

private theorem wave_energy {V : Set Torus} (hV : MeasurableSet V) :
    HasSum (fun n : ℤ => ‖fourierCoeff (setWave V) n‖^2) (torusHaar.real V) := by
  have h := hasSum_wave_autocorrelation hV 0
  have he : overlapSet V 0 = V := by ext; simp [overlapSet]
  rw [he] at h
  simpa only [fourier_eval_zero,Complex.real_smul,mul_one,Complex.reCLM_apply,Complex.ofReal_re] using (Complex.reCLM.hasSum h)

def waveWeight (V : Set Torus) (n : ℤ) : ℝ := ‖fourierCoeff (setWave V) n‖^2/torusHaar.real V

theorem waveWeight_nonneg (V : Set Torus) (n : ℤ) : 0 ≤ waveWeight V n :=
  div_nonneg (sq_nonneg _) measureReal_nonneg

theorem sum_waveWeight {V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V) :
    HasSum (waveWeight V) 1 := by
  unfold waveWeight
  simpa only [div_self hv.ne'] using (wave_energy hV).div_const (torusHaar.real V)

def waveLaw (V : Set Torus) (hV : MeasurableSet V) (hv : 0 < torusHaar.real V) : PMF ℤ :=
  ⟨fun n => ENNReal.ofReal (waveWeight V n),by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (waveWeight_nonneg V) (sum_waveWeight hV hv).summable,
      (sum_waveWeight hV hv).tsum_eq,ENNReal.ofReal_one]⟩

theorem waveWeight_le {V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V) (n : ℤ) :
    waveWeight V n ≤ torusHaar.real V := by
  have he : (fun x => ‖setWave V x‖) = V.indicator (fun _ => (1:ℝ)) := by
    funext x; by_cases h : x ∈ V <;> simp [setWave,h]
  have h := fourierCoeff_le_l1 (setWave V) n
  rw [he,integral_indicator_const _ hV] at h
  apply (div_le_iff₀ hv).mpr
  simpa [sq] using pow_le_pow_left₀ (norm_nonneg _) (by simpa using h : ‖fourierCoeff (setWave V) n‖ ≤ torusHaar.real V) 2

def shiftTransform (p : PMF ℤ) (θ : Torus) : ℂ := ∫ n, fourier n θ ∂p.toMeasure

theorem shiftTransform_waveLaw {V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V) (θ : Torus) :
    shiftTransform (waveLaw V hV hv) θ = ((torusHaar.real (overlapSet V θ)/torusHaar.real V:ℝ):ℂ) := by
  let p := waveLaw V hV hv
  have hi : Integrable (fun n : ℤ => fourier n θ) p.toMeasure :=
    (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun n => (norm_character n θ).le)).integrable le_rfl
  rw [shiftTransform,PMF.integral_eq_tsum _ _ hi]
  have h := (hasSum_wave_autocorrelation hV θ).div_const (torusHaar.real V:ℂ)
  rw [Complex.ofReal_div,← h.tsum_eq]
  apply tsum_congr; intro n
  change (ENNReal.ofReal (waveWeight V n)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (waveWeight_nonneg V n),waveWeight,Complex.real_smul,Complex.real_smul,Complex.ofReal_div]
  ring

end Littlewood
