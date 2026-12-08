module

public import Littlewood.AbelProjection
public import Littlewood.AtomTail

@[expose] public section

/-! Sharp half-line projection, its adjoint formula, and off-arc testing. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Littlewood

def lowerProjection (g : Torus → ℂ) (hg : MemLp g 2 torusHaar) (m : ℤ) : Lp ℂ 2 torusHaar :=
  fourierBasis.repr.symm (prefixSpectrum g hg m)

theorem projection_duality {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar) (m : ℤ) :
    ⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ = ∫ x, ⟪f x,lowerProjection g hg m x⟫_ℂ ∂torusHaar := by
  have he : ⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ = ⟪fourierVector f hf,prefixSpectrum g hg m⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]; apply tsum_congr; intro n
    change ⟪if n ≤ m then fourierCoeff f n else 0,fourierVector g hg n⟫_ℂ =
      ⟪fourierVector f hf n,if n ≤ m then fourierCoeff g n else 0⟫_ℂ
    split <;> simp [fourierVector_apply]
  have hmap := LinearIsometryEquiv.inner_map_map (fourierBasis (T := (1:ℝ))).repr (hf.toLp f) (lowerProjection g hg m)
  rw [he,show prefixSpectrum g hg m = fourierBasis.repr (lowerProjection g hg m) from (fourierBasis.repr.apply_symm_apply _).symm]
  rw [fourierVector,hmap,L2.inner_def]
  apply integral_congr_ae; filter_upwards [hf.coeFn_toLp] with x hx
  exact congrArg (fun z => ⟪z,lowerProjection g hg m x⟫_ℂ) hx

theorem lowerProjection_energy {g : Torus → ℂ} (hg : MemLp g 2 torusHaar) (m : ℤ) :
    (∫ x, ‖lowerProjection g hg m x‖^2 ∂torusHaar) ≤ ∫ x, ‖g x‖^2 ∂torusHaar := by
  let u := lowerProjection g hg m
  have hv : fourierVector (⇑u) (Lp.memLp u) = prefixSpectrum g hg m := by
    rw [fourierVector,Lp.toLp_coeFn]; exact fourierBasis.repr.apply_symm_apply _
  have hcut : prefixSpectrum g hg m = cutVector (fourierVector g hg) m := by
    ext n; change (if n ≤ m then fourierCoeff g n else 0) = if n ≤ m then fourierVector g hg n else 0
    rw [fourierVector_apply]
  rw [← fourierVector_energy (Lp.memLp u),hv,hcut,← fourierVector_energy hg]
  exact cutVector_norm_le _ _

theorem pairing_Cauchy {μ : Measure Torus} {f g : Torus → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, ⟪f x,g x⟫_ℂ ∂μ‖ ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂μ)*Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have he (x : Torus) : ‖⟪f x,g x⟫_ℂ‖ = ‖f x‖*‖g x‖ := by simp [RCLike.inner_apply,norm_mul,mul_comm]
  apply (norm_integral_le_integral_norm _).trans; simp_rw [he]
  simpa [Real.sqrt_eq_rpow,Real.rpow_two] using
    (integral_mul_norm_le_Lp_mul_Lq (p := (2:ℝ)) (q := (2:ℝ)) Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg))

theorem sharpAtom_pairing {R d M : ℝ} (hR : 0 < R) (hd : 2*d ≤ R) (hd0 : 0 ≤ d) (hM : 0 ≤ M)
    {b g : Torus → ℂ} (hb : MemLp b 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hzero : ∫ y, b y ∂torusHaar = 0) {c : Torus} (hs : Function.support b ⊆ Metric.closedBall c d)
    (hgfar : Function.support g ⊆ {x | R ≤ dist x c}) (hbound : ∀ x, ‖g x‖ ≤ M) :
    ‖∫ x, ⟪b x,lowerProjection g hg 0 x⟫_ℂ ∂torusHaar‖ ≤ (8*Real.pi*d/R)*(∫ y, ‖b y‖ ∂torusHaar)*M := by
  rw [← projection_duality hb hg]
  refine le_of_tendsto (abelConv_pairing_tendsto hb hg).norm ?_
  have hrange : ∀ᶠ r : ℝ in 𝓝[<]1, 0 < r ∧ r < 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hrange] with r hr
  let D := {x : Torus | R ≤ dist x c}
  have hm : MeasurableSet D := (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hi := hb.integrable (by norm_num : (1:ENNReal) ≤ 2)
  let B := torusConv b (abelKernel r)
  have hB := (abelConv_memLp hr.1.le hr.2 hi).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have he : (∫ x in D, ⟪B x,g x⟫_ℂ ∂torusHaar) = ∫ x, ⟪B x,g x⟫_ℂ ∂torusHaar := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx; rw [show g x = 0 from not_ne_iff.mp (fun h => hx (hgfar h)),inner_zero_right]
  change ‖∫ x, ⟪B x,g x⟫_ℂ ∂torusHaar‖ ≤ _
  rw [← he]
  calc
    _ ≤ ∫ x in D, ‖B x‖*M ∂torusHaar := norm_integral_le_of_norm_le (hB.norm.mul_const M).integrableOn
      (ae_of_all _ fun x => (norm_inner_le_norm (𝕜 := ℂ) (B x) (g x)).trans (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)))
    _ = _ := integral_mul_const ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (abelAtom_offArc hr.1.le hr.2 hR hd hd0 hi hzero hs) hM

end Littlewood
