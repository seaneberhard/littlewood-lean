module

public import Littlewood.Differences
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! Continuous one-sided multipliers for the exact-exponential-sum case of
Theorem 3.1. Uniform approximation of a real logarithmic profile, followed
by Cauchy's integral formula, suffices here. -/
noncomputable section
open MeasureTheory AddCircle Set Complex Real
namespace Littlewood

def boundary (G : ℂ → ℂ) (x : Torus) : ℂ := G (fourier 1 x)

theorem mean_boundary {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    (∫ x, boundary G x ∂torusHaar) = G 0 := by
  have hc := hG.diffContOnCl.circleIntegral_sub_inv_smul (c := 0) (R := 1) (w := 0)
    (Metric.mem_ball_self (by norm_num))
  have edge (θ : ℝ) : deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • G (circleMap 0 1 θ)) =
      I * G (circleMap 0 1 θ) := by
    rw [deriv_circleMap,sub_zero,smul_eq_mul,smul_eq_mul]
    have hn : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num)
    field_simp
  unfold circleIntegral at hc
  simp_rw [edge] at hc
  rw [intervalIntegral.integral_const_mul,smul_eq_mul] at hc
  have hparam (x : ℝ) : fourier 1 (x : Torus) = circleMap 0 1 ((2*π)*x) := by
    rw [fourier_coe_apply,circleMap_zero]
    push_cast; simp only [one_mul,Int.cast_one,mul_one,div_one]; congr 1; ring
  have hmeasure : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hmeasure,← AddCircle.intervalIntegral_preimage 1 0,zero_add]
  simp only [boundary,hparam]
  change (∫ x in (0:ℝ)..1, (fun θ => G (circleMap 0 1 θ)) (2*π*x)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun θ => G (circleMap 0 1 θ)) Real.two_pi_pos.ne',mul_zero,mul_one,Complex.real_smul]
  push_cast
  have he : (∫ θ in (0:ℝ)..2*π, G (circleMap 0 1 θ)) = (2*(π:ℂ))*G 0 :=
    mul_left_cancel₀ I_ne_zero (by linear_combination hc)
  rw [he]; field_simp [Real.pi_ne_zero]

theorem character_nat (j : ℕ) (x : Torus) : fourier (j:ℤ) x = fourier 1 x ^ j := by
  induction j with
  | zero => simp [fourier_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

theorem boundary_no_negative {G : ℂ → ℂ} (hG : Differentiable ℂ G) (n : ℤ) (hn : n < 0) :
    fourierCoeff (boundary G) n = 0 := by
  let k := (-n).toNat
  have hk : (k:ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have hk' : k ≠ 0 := by omega
  have hd : Differentiable ℂ (fun z : ℂ => z^k*G z) := (differentiable_id.pow _).mul hG
  have he := mean_boundary hd
  unfold fourierCoeff
  simp only [smul_eq_mul,← hk,character_nat,boundary]
  simpa [boundary,hk'] using he

private def reflected (j : ℤ) (a : ℂ) (z : ℂ) :=
  if j < 0 then (starRingEnd ℂ a)*z^j.natAbs
  else if j = 0 then (a.re:ℂ) else a*z^j.natAbs

private theorem re_reflected (j : ℤ) (a : ℂ) (x : Torus) :
    (reflected j a (fourier 1 x)).re = (a*fourier j x).re := by
  unfold reflected
  split_ifs with hn hz
  · have h : (j.natAbs:ℤ) = -j := by rw [Int.natCast_natAbs,abs_of_neg hn]
    rw [← character_nat,h,fourier_neg,← map_mul,Complex.conj_re]
  · subst j; simp only [fourier_zero,mul_one,Complex.ofReal_re]
  · have h : (j.natAbs:ℤ) = j := by rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt hn)]
    rw [← character_nat,h]

private theorem reflected_center (j : ℤ) (a : ℂ) : (reflected j a 0).im = 0 := by
  by_cases h : j = 0
  · simp [reflected,h]
  · have hn : j.natAbs ≠ 0 := by simpa using h
    simp [reflected,h,hn]

/-- Approximate a continuous real profile by the real part of the boundary
values of an entire function, with real value at the origin. -/
theorem real_boundary_approx (F : C(Torus,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (P 0).im = 0 ∧
      ∀ x, |(boundary P x).re - F x| < ε := by
  let f : C(Torus,ℂ) := ⟨fun x => (F x:ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have hcls : f ∈ closure (Submodule.span ℂ (range (@fourier (1:ℝ))) : Set C(Torus,ℂ)) := by
    change f ∈ (Submodule.span ℂ (range (@fourier (1:ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hcls ε hε
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let P (z : ℂ) := ∑ j ∈ c.support, reflected j (c j) z
  have hr (x) : (boundary P x).re = (g x).re := by
    change (∑ j ∈ c.support, reflected j (c j) (fourier 1 x)).re = _
    rw [Complex.re_sum,← hc]
    simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.re_sum,re_reflected]
  refine ⟨P,?_,?_,fun x => ?_⟩
  · apply Differentiable.fun_sum
    intro i _
    by_cases hn : i < 0 <;> by_cases hz : i = 0 <;> unfold reflected <;> simp [hn,hz]
  · simp [P,Complex.im_sum,reflected_center]
  · rw [hr]
    have hh := ContinuousMap.norm_coe_le_norm (g-f) x
    rw [dist_comm,dist_eq_norm] at hfg
    exact (Complex.abs_re_le_norm ((g-f) x)).trans_lt (hh.trans_lt hfg)

set_option maxHeartbeats 750000 in
theorem continuous_outer_approx (F : C(Torus,ℝ)) (hF : ∀ x, 0 ≤ F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C(Torus,ℂ), (∀ n : ℤ, n < 0 → fourierCoeff u n = 0) ∧
      (∀ x, Real.exp (-F x / 2 - ε) ≤ ‖u x‖ ∧ ‖u x‖ ≤ Real.exp (-F x / 2)) ∧
      (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ (∫ x, F x ∂torusHaar)+2*ε := by
  let A : C(Torus,ℝ) := ⟨fun x => -F x/2-ε/2,by fun_prop⟩
  obtain ⟨P,hP,hreal,hclose⟩ := real_boundary_approx A (half_pos hε)
  let u : C(Torus,ℂ) := ⟨boundary (fun z => Complex.exp (P z)),
    (Complex.continuous_exp.comp hP.continuous).comp (fourier 1).continuous⟩
  have hr (x : Torus) : -F x/2-ε ≤ (boundary P x).re ∧ (boundary P x).re ≤ -F x/2 := by
    have hh := abs_lt.mp (hclose x)
    dsimp [A] at hh
    constructor <;> linarith
  have hnorm (x : Torus) : ‖u x‖ = Real.exp ((boundary P x).re) := Complex.norm_exp _
  have hb (x : Torus) : ‖u x‖ ≤ 1 := by rw [hnorm,Real.exp_le_one_iff]; linarith [(hr x).2,hF x]
  have hpcont : Continuous (boundary P) := hP.continuous.comp (fourier 1).continuous
  have hpu := hpcont.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have huint := u.continuous.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have hcenter : (∫ x, (boundary P x).re ∂torusHaar) = (P 0).re := by
    change (∫ x, RCLike.re (boundary P x) ∂torusHaar) = _
    rw [integral_re hpu,mean_boundary hP]; rfl
  have hu0 : (∫ x, (u x).re ∂torusHaar) = Real.exp (P 0).re := by
    change (∫ x, RCLike.re (u x) ∂torusHaar) = _
    rw [integral_re huint]
    change (∫ x, boundary (fun z => Complex.exp (P z)) x ∂torusHaar).re = _
    rw [mean_boundary (G := fun z => Complex.exp (P z)) (Complex.differentiable_exp.comp hP)]
    simp [Complex.exp_re,hreal]
  have herr (x : Torus) : ‖u x-1‖^2 ≤ 2*(1-(u x).re) := by
    rw [Complex.sq_norm,Complex.normSq_sub]; simp only [Complex.normSq_one,map_one,mul_one]
    nlinarith [Complex.sq_norm (u x),sq_nonneg (1-‖u x‖),mul_nonneg (sub_nonneg.mpr (hb x))
      (show 0 ≤ 1+‖u x‖ by positivity)]
  have integ {g : Torus → ℝ} (hg : Continuous g) : Integrable g torusHaar :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdist := integral_mono (μ := torusHaar)
    (integ ((u.continuous.sub continuous_const).norm.pow 2))
    (integ (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp u.continuous)))) herr
  change (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ ∫ x, 2*(1-(u x).re) ∂torusHaar at hdist
  rw [integral_const_mul,integral_sub (f := fun _ : Torus => (1:ℝ)) (g := fun x => (u x).re) (integrable_const _) (integ (Complex.continuous_re.comp u.continuous)),
    integral_const,probReal_univ,one_smul,hu0] at hdist
  have hmean := integral_mono (μ := torusHaar)
    (integ ((F.continuous.neg.div_const 2).sub continuous_const))
    (integ (Complex.continuous_re.comp hpcont)) (fun x => (hr x).1)
  change (∫ x, -F x/2-ε ∂torusHaar) ≤ ∫ x, (boundary P x).re ∂torusHaar at hmean
  rw [integral_sub (f := fun x : Torus => -F x/2) (g := fun _ => ε) (integ (F.continuous.neg.div_const 2)) (integrable_const _),integral_div,
    integral_neg,integral_const,probReal_univ,one_smul,hcenter] at hmean
  refine ⟨u,fun n hn => boundary_no_negative (Complex.differentiable_exp.comp hP) n hn,
    fun x => ⟨by rw [hnorm]; exact Real.exp_le_exp.mpr (hr x).1,by rw [hnorm]; exact Real.exp_le_exp.mpr (hr x).2⟩,?_⟩
  linarith [Real.add_one_le_exp (P 0).re]

end Littlewood
