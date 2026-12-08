module

public import Littlewood.ChordMahler

@[expose] public section

/-! The unit-circle boundary case of the one-variable Jensen formula.
Regularizing the squared chord from above gives its logarithmic mean.
Fatou's lemma first proves that the logarithm is absolutely integrable. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Littlewood

private theorem integrable_of_finite_means {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {L : ℝ} (hi : ∀ n,Integrable (f n) μ)
    (pos : ∀ n,0 ≤ᵐ[μ] f n) (gm : AEStronglyMeasurable g μ) (gp : 0 ≤ᵐ[μ] g)
    (pt : ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (mv : Tendsto (fun n => ∫ x,f n x ∂μ) atTop (𝓝 L)) : Integrable g μ := by
  refine ⟨gm,(hasFiniteIntegral_iff_ofReal gp).mpr ?_⟩
  have fat := lintegral_liminf_le' (μ := μ) (u := atTop) (f := fun n x => ENNReal.ofReal (f n x))
    (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi n).aemeasurable)
  have eq : (∫⁻ x,ENNReal.ofReal (g x) ∂μ)=(∫⁻ x,liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ) := by
    apply lintegral_congr_ae
    filter_upwards [pt] with x hx using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (pos _)] at fat
  have m : Tendsto (fun n => ENNReal.ofReal (∫ x,f n x ∂μ)) atTop (𝓝 (ENNReal.ofReal L)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp mv
  rw [m.liminf_eq] at fat
  exact eq.le.trans_lt (fat.trans_lt ENNReal.ofReal_lt_top)

theorem log_chord_integrable_mean :
    Integrable (fun x : Torus => log ‖1-fourier 1 x‖) torusHaar ∧
    (∫ x : Torus,log ‖1-fourier 1 x‖ ∂torusHaar)=0 := by
  let u (x : Torus) := ‖1-fourier 1 x‖^2
  let r (n : ℕ) : ℝ := 1/(n+1)
  let f (n : ℕ) (x : Torus) := log 5-log (r n+u x)
  let g (x : Torus) := log 5-log (u x)
  have uc : Continuous u := ((continuous_const.sub (fourier 1).continuous).norm).pow 2
  have un (x) : 0 ≤ u x := sq_nonneg _
  have ub (x) : u x ≤ 4 := by
    have b := norm_sub_le (1:ℂ) (fourier 1 x); rw [norm_character,norm_one] at b
    exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by norm_num)
  have rp (n) : 0<r n := by dsimp [r]; positivity
  have rb (n) : r n ≤ 1 := by dsimp [r]; apply (div_le_iff₀ (by positivity)).mpr; simp
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have up : ∀ᵐ x ∂torusHaar,0<u x := nonzero_character_ae.mono fun x hx => pow_pos (norm_pos_iff.mpr hx) _
  have fi (n) : Integrable (fun x => log (r n+u x)) torusHaar :=
    ((continuous_const.add uc).log (fun x => (add_pos_of_pos_of_nonneg (rp n) (un x)).ne')).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ip (n) : Integrable (f n) torusHaar := (integrable_const _).sub (fi n)
  have fp (n) : 0 ≤ᵐ[torusHaar] f n := Eventually.of_forall fun x => sub_nonneg.mpr
    (log_le_log (add_pos_of_pos_of_nonneg (rp n) (un x)) (by linarith only [rb n,ub x]))
  have gp : 0 ≤ᵐ[torusHaar] g := up.mono fun x hx => sub_nonneg.mpr (log_le_log hx (by linarith only [ub x]))
  have pt : ∀ᵐ x ∂torusHaar,Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [up] with x hx
    have ht : Tendsto (fun n => r n+u x) atTop (𝓝 (u x)) := by simpa only [zero_add] using rt.add_const (u x)
    exact tendsto_const_nhds.sub (ht.log hx.ne')
  let M (s : ℝ) := (s+2+√(s*(s+4)))/2
  have mc : Continuous M := by dsimp [M]; fun_prop
  have m0 : M 0=1 := by norm_num [M]
  have ev (n) : (∫ x,log (r n+u x) ∂torusHaar)=log (M (r n)) := by
    simpa only [one_mul,mul_one,M,u] using Diagrams.Quadrature.log_mean_affine_chord (rp n) (show 0 ≤ (1:ℝ) by norm_num)
  have mv : Tendsto (fun n => ∫ x,f n x ∂torusHaar) atTop (𝓝 (log 5)) := by
    have t₁ := (mc.continuousAt.tendsto.comp rt).log (show M 0 ≠ 0 by rw [m0]; norm_num)
    have id (n) : (∫ x,f n x ∂torusHaar)=log 5-log (M (r n)) := by
      rw [show (∫ x,f n x ∂torusHaar)=_ from integral_sub (integrable_const (log 5)) (fi n),ev]; simp
    simp_rw [id]; simpa only [Function.comp_apply,m0,log_one,sub_zero] using (tendsto_const_nhds (x := log 5)).sub t₁
  have it : Integrable g torusHaar := integrable_of_finite_means ip fp (measurable_const.sub (measurable_log.comp uc.measurable)).aestronglyMeasurable gp pt mv
  have mono : ∀ᵐ x ∂torusHaar,Monotone fun n => f n x := by
    apply Eventually.of_forall
    intro x n m nm; dsimp only [f]; apply sub_le_sub_left
    apply log_le_log (add_pos_of_pos_of_nonneg (rp m) (un x))
    apply add_le_add_left; dsimp [r]; apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ nm
  have mg := tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone ip it mono pt) mv
  have id (x) : log (u x) = 2*log ‖1-fourier 1 x‖ := by simp [u,log_pow]
  have back (x) : log ‖1-fourier 1 x‖=(log 5-g x)/2 := by change log ‖1-fourier 1 x‖=(log 5-(log 5-log (u x)))/2; rw [id]; ring
  have hi : Integrable (fun x : Torus => log ‖1-fourier 1 x‖) torusHaar := by
    simp_rw [back]; exact ((integrable_const _).sub it).div_const _
  refine ⟨hi,?_⟩; simp_rw [back]; rw [integral_div,integral_sub (integrable_const _) it,mg]; simp

end Littlewood
