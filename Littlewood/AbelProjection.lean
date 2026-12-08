module

public import Littlewood.CauchyKernel
public import Littlewood.RandomPrefixes
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! Identification of the Abel convolution with the nonpositive projection in
the weak limit. All pairings use the paper's actual Fourier coefficients. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Littlewood

private theorem negativeCharacter_pow (x : Torus) (j : ℕ) :
    fourier (-1) x ^ j = fourier (-(j:ℤ)) x := by
  induction j with
  | zero => simp only [pow_zero,Nat.cast_zero,neg_zero,fourier_zero]
  | succ j ih =>
    rw [pow_succ,ih,← fourier_add,show -(j:ℤ)+(-1) = -((j+1:ℕ):ℤ) by push_cast; ring]

private theorem coeff_character (k n : ℤ) :
    fourierCoeff (fourier (T := (1:ℝ)) k) n = if n = k then 1 else 0 := by
  have he : (trigPoly {k} (fun _ => 1) : Torus → ℂ) = fourier k := by
    funext x; simp only [trigPoly_apply,Finset.sum_singleton,one_mul]
  simpa only [he,Finset.mem_singleton] using (coeff_trigPoly {k} (fun _ => 1) n)

def abelWeight (r : ℝ) (n : ℤ) : ℂ := if n ≤ 0 then (r:ℂ)^(-n).toNat else 0

theorem coeff_abelKernel {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℤ) :
    fourierCoeff (abelKernel r) n = abelWeight r n := by
  let F (j : ℕ) (x : Torus) := fourier (-n) x*((r:ℂ)*fourier (-1) x)^j
  have hnorm (x : Torus) : ‖(r:ℂ)*fourier (-1) x‖ = r := by
    rw [norm_mul,norm_character,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hi (j : ℕ) : Integrable (F j) torusHaar := by
    exact ((fourier (-n)).continuous.mul ((continuous_const.mul (fourier (-1)).continuous).pow j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun j => ∫ x, ‖F j x‖ ∂torusHaar) := by
    simpa only [F,norm_mul (fourier (-n) _) _,norm_character,one_mul,norm_pow,hnorm,integral_const,probReal_univ,one_smul] using summable_geometric_of_lt_one hr hr'
  have hval (x : Torus) : ∑' j, F j x = fourier (-n) x*abelKernel r x :=
    ((hasSum_geometric_of_norm_lt_one ((hnorm x).trans_lt hr')).mul_left _).tsum_eq
  have hterm (j : ℕ) : (∫ x, F j x ∂torusHaar) = if n = -(j:ℤ) then (r:ℂ)^j else 0 := by
    have he (x : Torus) : F j x = (r:ℂ)^j*(fourier (-n) x*fourier (-(j:ℤ)) x) := by
      dsimp only [F]; rw [mul_pow,negativeCharacter_pow]; ring
    simp_rw [he]; rw [integral_const_mul]
    change (r:ℂ)^j*fourierCoeff (fourier (-(j:ℤ))) n = _
    rw [coeff_character]; split <;> simp
  change (∫ x, fourier (-n) x*abelKernel r x ∂torusHaar) = _
  simp_rw [← hval]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [hterm]
  by_cases hn : n ≤ 0
  · rw [tsum_eq_single (-n).toNat,abelWeight,if_pos hn,if_pos (by omega)]
    intro j hj; exact if_neg (by omega)
  · have he (j : ℕ) : (if n = -(j:ℤ) then (r:ℂ)^j else 0) = 0 := if_neg (by omega)
    simp only [he,tsum_zero,abelWeight,if_neg hn]

theorem abelConv_memLp {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {f : Torus → ℂ}
    (hf : Integrable f torusHaar) : MemLp (torusConv f (abelKernel r)) 2 torusHaar := by
  have hK := abelKernel_continuous hr hr'
  have hi : Integrable (abelKernel r) torusHaar := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM⟩ := (isCompact_range hK).isBounded.exists_norm_le
  apply MemLp.of_bound (hf.integrable_convolution _ hi).1 ((∫ y, ‖f y‖ ∂torusHaar)*M)
  apply ae_of_all; intro x
  change ‖∫ y, f y*abelKernel r (x-y) ∂torusHaar‖ ≤ _
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _ ⟨x-y,rfl⟩) (norm_nonneg _)

theorem abelConv_pairing_tendsto {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar) :
    Tendsto (fun r : ℝ => ∫ x, ⟪torusConv f (abelKernel r) x,g x⟫_ℂ ∂torusHaar) (𝓝[<]1)
      (𝓝 ⟪prefixSpectrum f hf 0,fourierVector g hg⟫_ℂ) := by
  let a := fourierVector f hf
  let b := fourierVector g hg
  let H (r : ℝ) (n : ℤ) := ⟪a n*abelWeight r n,b n⟫_ℂ
  have hrange : ∀ᶠ r : ℝ in 𝓝[<]1, 0 < r ∧ r < 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hs := summable_norm_iff.mpr (lp.summable_inner (𝕜 := ℂ) a b)
  have lim (n : ℤ) : Tendsto (fun r => H r n) (𝓝[<]1) (𝓝 ⟪prefixSpectrum f hf 0 n,b n⟫_ℂ) := by
    by_cases hn : n ≤ 0
    · have h : Continuous (fun r : ℝ => ⟪a n*((r:ℂ)^(-n).toNat),b n⟫_ℂ) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow _)).inner continuous_const
      simpa only [H,abelWeight,hn,if_true,prefixSpectrum,Complex.ofReal_one,one_pow,mul_one,a,fourierVector_apply] using
        (h.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    · simp only [H,abelWeight,hn,if_false,mul_zero,inner_zero_left,prefixSpectrum]; exact tendsto_const_nhds
  have bound : ∀ᶠ r : ℝ in 𝓝[<]1, ∀ n, ‖H r n‖ ≤ ‖⟪a n,b n⟫_ℂ‖ := by
    filter_upwards [hrange] with r hr n
    have hw : ‖abelWeight r n‖ ≤ 1 := by
      unfold abelWeight; split
      · rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
        exact pow_le_one₀ hr.1.le hr.2.le
      · simp
    simp only [H,RCLike.inner_apply,norm_mul,RCLike.norm_conj]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg (a n)) hw) (norm_nonneg (b n))]
  rw [lp.inner_eq_tsum]
  apply (tendsto_tsum_of_dominated_convergence hs lim bound).congr'
  filter_upwards [hrange] with r hr
  have hi := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hK : Integrable (abelKernel r) torusHaar := (abelKernel_continuous hr.1.le hr.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF := abelConv_memLp hr.1.le hr.2 hi
  have e (n : ℤ) : H r n = ⟪fourierVector _ hF n,b n⟫_ℂ := by
    simp only [H,a,fourierVector_apply,coeff_torusConv hi hK,coeff_abelKernel hr.1.le hr.2]
  simp_rw [e]
  rw [← lp.inner_eq_tsum]
  change ⟪fourierBasis.repr (hF.toLp _),fourierBasis.repr (hg.toLp g)⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  exact congrArg₂ (inner (𝕜 := ℂ)) hx hy

end Littlewood
