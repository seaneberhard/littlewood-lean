module

public import Littlewood.PrefixMultiplier

@[expose] public section

/-! Exact Fourier truncations containing any prescribed finite set converge
in L¹, and the logarithmic scale mass is 1-Lipschitz in that norm. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace Littlewood

theorem coeff_ae {f g : Torus → ℂ} (h : f =ᵐ[torusHaar] g) (i : ℤ) : fourierCoeff f i = fourierCoeff g i :=
  integral_congr_ae (h.mono fun _ he => by simp [he])

theorem partial_sum_approx {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (T : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ S : Finset ℤ, T ⊆ S ∧
      (∫ x, ‖trigPoly S (fourierCoeff f) x-f x‖ ∂torusHaar) < δ := by
  let F := hf.toLp f
  have hh := hasSum_fourier_series_L2 F
  have hel (i : ℤ) : fourierCoeff (⇑F) i = fourierCoeff f i := coeff_ae hf.coeFn_toLp i
  simp only [hel] at hh
  obtain ⟨S,hTS,hnear⟩ := ((eventually_ge_atTop T).and ((Metric.tendsto_nhds.mp hh) δ hδ)).exists
  refine ⟨S,hTS,?_⟩
  let P := trigPoly S (fourierCoeff f)
  let G := (ContinuousMap.toLp 2 torusHaar ℂ) P
  have hm : G = ∑ i ∈ S, fourierCoeff f i • fourierLp 2 i := by
    dsimp only [G,P,trigPoly]; rw [map_sum]; simp only [map_smul,fourierLp]
  change dist (∑ i ∈ S, fourierCoeff f i • fourierLp 2 i) F < δ at hnear
  rw [← hm,dist_eq_norm] at hnear
  let D (x : Torus) := P x-f x
  have hd : MemLp D 2 torusHaar := (cm_l2 P).sub hf
  have hdiff : (⇑(G-F) : Torus → ℂ) =ᵐ[torusHaar] D :=
    (Lp.coeFn_sub G F).trans (((ContinuousMap.coeFn_toLp (p := 2) torusHaar P).sub hf.coeFn_toLp))
  have h₁ := eLpNorm_le_eLpNorm_of_exponent_le (f := D) (μ := torusHaar) (by norm_num : (1:ENNReal) ≤ 2)
  have hI := ofReal_integral_norm_eq_lintegral_eNorm (hd.integrable (by norm_num))
  rw [← eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable] at hI
  rw [Lp.norm_def,eLpNorm_congr_ae hdiff] at hnear
  exact ((ENNReal.ofReal_le_iff_le_toReal hd.eLpNorm_ne_top).mp (hI.le.trans h₁)).trans_lt hnear

private theorem kernel_deriv {s : ℝ} (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun x => kernel x s) (2*a/(s^2+a^2)) a := by
  have h := ((((hasDerivAt_id a).div_const s).pow 2).const_add 1).log (by dsimp; positivity)
  change HasDerivAt (fun x => log (1 + (x / s)^2)) _ _
  convert h using 1 <;> simp only [id_eq, Pi.pow_apply, Pi.div_apply, Pi.one_apply, Pi.add_apply, pow_one] <;> field_simp [hs.ne'] <;> ring
  rw [mul_assoc a s s⁻¹,mul_inv_cancel₀ hs.ne',mul_one]

theorem kernel_lipschitz {s : ℝ} (hs : 0 < s) (a b : ℝ) : |kernel a s-kernel b s| ≤ s⁻¹*|a-b| := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
    (fun x _ => (kernel_deriv hs x).hasDerivWithinAt) _ convex_univ (mem_univ b) (mem_univ a)
  intro x _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < s^2+x^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hs]
  nlinarith only [sq_nonneg (s-|x|),sq_abs x]

theorem scaleMass_upper_l1 {s : ℝ} (hs : 0 < s) {f g : Torus → ℂ}
    (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar) (hm : Measurable f) (hn : Measurable g) :
    scaleMass torusHaar g s ≤ scaleMass torusHaar f s + ∫ x, ‖g x-f x‖ ∂torusHaar := by
  have hi := integrable_kernel_slice (μ := torusHaar) f hm (hf.integrable_norm_pow (p := 2) (by decide)) s
  have hj := integrable_kernel_slice (μ := torusHaar) g hn (hg.integrable_norm_pow (p := 2) (by decide)) s
  have hd : Integrable (fun x => ‖g x-f x‖) torusHaar := ((hg.sub hf).integrable (by norm_num)).norm
  have hb (x : Torus) : kernel ‖g x‖ s ≤ kernel ‖f x‖ s + s⁻¹*‖g x-f x‖ := by
    have h := (le_abs_self _).trans ((kernel_lipschitz hs ‖g x‖ ‖f x‖).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (inv_nonneg.mpr hs.le)))
    linarith
  have hI := integral_mono hj (hi.add (hd.const_mul (s⁻¹))) hb
  change _ ≤ ∫ x, kernel ‖f x‖ s + s⁻¹*‖g x-f x‖ ∂torusHaar at hI
  rw [integral_add hi (hd.const_mul _),integral_const_mul] at hI
  apply (mul_le_mul_of_nonneg_left hI hs.le).trans_eq
  unfold scaleMass; field_simp

end Littlewood
