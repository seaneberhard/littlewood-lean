module

public import Littlewood.ShiftLaw

@[expose] public section

/-! The quadratic estimate for a random modulation in Lemma 3.12. Parseval
turns the particular probability law of Proposition 2.11 into convolution
with an indicator. Cauchy–Schwarz on each fiber gives the overlap bound. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

theorem norm_setIntegral_sq {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (D : Set Torus) :
    ‖∫ y in D, f y ∂torusHaar‖^2 ≤ torusHaar.real D * ∫ y in D, ‖f y‖^2 ∂torusHaar := by
  let μ := torusHaar.restrict D
  have h : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa [μ] using hf.restrict (s := D)
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (μ := μ) (p := ENNReal.ofReal (2:ℝ)) (1:ℂ)) h
  simp only [norm_one,one_mul,Real.one_rpow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,Real.rpow_two,one_pow] at hcs
  have hbound := (norm_integral_le_integral_norm (μ := μ) f).trans hcs
  have hs := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hs
  simpa [μ,Measure.real] using hs

def convFiber (S V : Set Torus) (x : Torus) := {y | y ∈ S ∧ x-y ∈ V}

theorem convFiber_measurable {S V : Set Torus} (hS : MeasurableSet S) (hV : MeasurableSet V)
    (x : Torus) : MeasurableSet (convFiber S V x) :=
  hS.inter (hV.preimage (measurable_const.sub measurable_id))

theorem convFiber_progression (S : Set Torus) (Q : ThickProgression) (x : Torus) :
    convFiber S Q.carrier x = S ∩ translateSet x Q.carrier := by
  ext y
  constructor
  · rintro ⟨hy,hxy⟩
    exact ⟨hy,-(x-y),ThickProgression.neg_mem hxy,by change x + -(x-y) = y; simp⟩
  · rintro ⟨hy,z,hz,rfl⟩
    exact ⟨hy,by simpa using ThickProgression.neg_mem hz⟩

theorem parseval_function {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) :
    ∑' n : ℤ, ‖fourierCoeff f n‖^2 = ∫ x, ‖f x‖^2 ∂torusHaar := by
  have h := tsum_sq_fourierCoeff (hf.toLp f)
  simp_rw [coeff_ae hf.coeFn_toLp] at h
  exact h.trans (integral_congr_ae (hf.coeFn_toLp.mono fun _ e => by simp [e]))

/-- The mixed fourth moment costs at most the maximum overlap of the two
supports, times their two L² energies. This is uniform under modulations. -/
theorem mixed_fourier_overlap {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    {S V : Set Torus} (hs : Function.support f ⊆ S) (hv : Function.support g ⊆ V)
    {δ : ℝ} (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ) :
    (∑' n : ℤ, ‖fourierCoeff f n‖^2*‖fourierCoeff g n‖^2) ≤
      δ*((∫ y, ‖f y‖^2 ∂torusHaar)*(∫ y, ‖g y‖^2 ∂torusHaar)) := by
  let F := torusConv f g
  let a (x : Torus) := ‖f x‖^2
  let b (x : Torus) := ‖g x‖^2
  let G := convolution a b (ContinuousLinearMap.mul ℝ ℝ) torusHaar
  have ha : Integrable a torusHaar := hf.integrable_norm_pow (p := 2) (by decide)
  have hb : Integrable b torusHaar := hg.integrable_norm_pow (p := 2) (by decide)
  have hG : Integrable G torusHaar := ha.integrable_convolution _ hb
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have hm : AEStronglyMeasurable F torusHaar := (hfi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgi).1
  have hpoint : ∀ᵐ x ∂torusHaar, ‖F x‖^2 ≤ δ*G x := by
    filter_upwards [ha.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hb] with x hx
    let u (y : Torus) := f y*g (x-y)
    have hu : MemLp u 2 torusHaar := by
      apply (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.convolution_integrand_snd (ContinuousLinearMap.mul ℂ ℂ) hg.aestronglyMeasurable x)).mpr
      change Integrable (fun y => ‖f y*g (x-y)‖^2) torusHaar
      simpa only [norm_mul,mul_pow] using (show Integrable (fun y => ‖f y‖^2*‖g (x-y)‖^2) torusHaar from hx)
    have hzero (y : Torus) (hy : y ∉ convFiber S V x) : u y = 0 := by
      by_cases h : f y = 0
      · simp [u,h]
      · have h' : g (x-y) = 0 := not_ne_iff.mp (fun hz => hy ⟨hs h,hv hz⟩)
        simp [u,h']
    have h₁ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := torusHaar) hzero
    have h₂ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := torusHaar) (s := convFiber S V x)
      (f := fun y => ‖u y‖^2) (fun y hy => by simp [hzero y hy])
    change ‖∫ y, u y ∂torusHaar‖^2 ≤ _
    rw [← h₁]
    apply (norm_setIntegral_sq hu _).trans
    rw [h₂]
    simpa only [u,norm_mul,mul_pow,G,convolution,ContinuousLinearMap.mul_apply',a,b] using
      mul_le_mul_of_nonneg_right (hδ x) (integral_nonneg (μ := torusHaar) fun y => sq_nonneg ‖u y‖)
  have hF : MemLp F 2 torusHaar := (memLp_two_iff_integrable_sq_norm hm).mpr
    ((hG.const_mul δ).mono' (hm.norm.pow 2) (by simpa only [Real.norm_of_nonneg (sq_nonneg ‖F _‖)] using hpoint))
  have he (n : ℤ) : ‖fourierCoeff f n‖^2*‖fourierCoeff g n‖^2 = ‖fourierCoeff F n‖^2 := by
    simp [F,coeff_torusConv hfi hgi,norm_mul,mul_pow]
  simp_rw [he]
  rw [parseval_function hF]
  calc
    _ ≤ ∫ x, δ*G x ∂torusHaar := integral_mono_ae (hF.integrable_norm_pow (p := 2) (by decide)) (hG.const_mul δ) hpoint
    _ = _ := by rw [integral_const_mul]; congr 1; exact integral_convolution _ ha hb

/-- Mean square of a Fourier coefficient sampled under the law of V.
The bound uses only the largest fiber of S × V under addition. -/
theorem shift_variance_bound {S V : Set Torus} (hV : MeasurableSet V)
    (hv : 0 < torusHaar.real V) (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {a : Torus → ℂ} (ha : MemLp a 2 torusHaar) (hsupp : Function.support a ⊆ S)
    {δ : ℝ} (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ) :
    (∫ n, ‖fourierCoeff a n‖^2 ∂p.toMeasure) ≤ δ * ∫ y, ‖a y‖^2 ∂torusHaar := by
  have hw : MemLp (setWave V) 2 torusHaar := (memLp_const (1:ℂ)).indicator hV.nullMeasurableSet
  have hws : Function.support (setWave V) ⊆ V := by
    intro x hx; by_contra hz; exact hx (by simp [setWave,hz])
  have hi : (∫ y, ‖setWave V y‖^2 ∂torusHaar) = torusHaar.real V := by
    have he (y : Torus) : ‖setWave V y‖^2 = V.indicator (fun _ => (1:ℝ)) y := by
      by_cases h : y ∈ V <;> simp [setWave,h]
    simp_rw [he]; rw [integral_indicator_const _ hV]; simp
  have henergy := mixed_fourier_overlap ha hw hsupp hws hδ
  rw [hi] at henergy
  have hpint : Integrable (fun n : ℤ => ‖fourierCoeff a n‖^2) p.toMeasure := by
    apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable
      ((∫ y, ‖a y‖ ∂torusHaar)^2) ?_).integrable le_rfl
    apply ae_of_all; intro n
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖fourierCoeff a n‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (fourierCoeff_le_l1 a n) 2
  rw [PMF.integral_eq_tsum _ _ hpint]
  have ht (n : ℤ) : (p n).toReal • ‖fourierCoeff a n‖^2 =
      (‖fourierCoeff a n‖^2*‖fourierCoeff (setWave V) n‖^2)/torusHaar.real V := by
    rw [hp,waveWeight,smul_eq_mul]; ring
  simp_rw [ht]
  rw [tsum_div_const]
  exact (div_le_iff₀ hv).mpr (henergy.trans_eq (mul_assoc ..).symm)

end Littlewood
