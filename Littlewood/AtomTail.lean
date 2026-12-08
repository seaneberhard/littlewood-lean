module

public import Littlewood.CauchyKernel

@[expose] public section

/-! Integrated cancellation for a mean-zero function on an arc. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

def tailEnvelope (R : ℝ) (c x : Torus) : ℝ := 1/(R+dist x c)^2

theorem tailEnvelope_continuous {R : ℝ} (hR : 0 < R) (c : Torus) : Continuous (tailEnvelope R c) :=
  continuous_const.div ((continuous_const.add (continuous_id.dist continuous_const)).pow 2)
    (fun x => pow_ne_zero 2 (add_pos_of_pos_of_nonneg hR (dist_nonneg : 0 ≤ dist x c)).ne')

theorem tailEnvelope_integral {R : ℝ} (hR : 0 < R) (c : Torus) :
    (∫ x, tailEnvelope R c x ∂torusHaar) ≤ 2/R := by
  let F (x : ℝ) := 1/(R+|x|)^2
  have hc : Continuous F := continuous_const.div ((continuous_const.add continuous_abs).pow 2)
    (fun x => pow_ne_zero 2 (add_pos_of_pos_of_nonneg hR (abs_nonneg x)).ne')
  have hvol : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  have htranslate : (∫ x, tailEnvelope R c x ∂torusHaar) = ∫ x : Torus, 1/(R+‖x‖)^2 := by
    simpa only [hvol,tailEnvelope,dist_eq_norm] using
      (integral_sub_right_eq_self (μ := torusHaar) (fun x : Torus => 1/(R+‖x‖)^2) c)
  rw [htranslate,← AddCircle.integral_preimage (1:ℝ) (-1/2),show (-1/2:ℝ)+1 = 1/2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)]
  have hreal : (∫ x in (-1/2:ℝ)..1/2, 1/(R+‖(x:Torus)‖)^2) = ∫ x in (-1/2:ℝ)..1/2, F x := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    change 1/(R+‖(x:Torus)‖)^2 = 1/(R+|x|)^2
    have h : |x| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := x) one_ne_zero).mpr (by simpa using h)]
  have heven : (∫ x in (-1/2:ℝ)..0, F x) = ∫ x in (0:ℝ)..1/2, F x := by
    simpa [F,neg_div] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) F).symm
  have hhalf : (∫ x in (0:ℝ)..1/2, F x) = -(R+1/2)⁻¹ - (-R⁻¹) := by
    have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) (1/2)) : HasDerivAt (fun t : ℝ => -(R+t)⁻¹) (F x) x := by
      rw [uIcc_of_le (by norm_num)] at hx
      have hn : R+x ≠ 0 := (add_pos_of_pos_of_nonneg hR hx.1).ne'
      simpa [F,abs_of_nonneg hx.1,neg_div,Pi.neg_def,Pi.inv_def] using (((hasDerivAt_id x).const_add R).inv hn).neg
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..)
  rw [hreal,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (a := -1/2) (b := 0)) (hc.intervalIntegrable (a := 0) (b := 1/2)),heven,hhalf]
  rw [show 2/R = 2*R⁻¹ by ring]; linarith [inv_nonneg.mpr (show 0 ≤ R+1/2 by linarith)]

/-- The far field of a single mean-zero atom, with a continuous integrable majorant. -/
theorem abelAtom_pointwise {r R d : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hR : 0 < R)
    (hd : 2*d ≤ R) {b : Torus → ℂ} (hb : Integrable b torusHaar) (hc : ∫ y, b y ∂torusHaar = 0)
    {c : Torus} (hs : Function.support b ⊆ Metric.closedBall c d) {x : Torus} (hx : R ≤ dist x c) :
    ‖torusConv b (abelKernel r) x‖ ≤ (4*Real.pi*d*(∫ y, ‖b y‖ ∂torusHaar))*tailEnvelope R c x := by
  have hK := abelKernel_continuous hr hr'
  let K (y : Torus) := abelKernel r (x-y)
  have hcont : Continuous K := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => b y*K y) torusHaar :=
    by
      obtain ⟨M,hM⟩ := (isCompact_range hcont).isBounded.exists_norm_le
      simpa only [mul_comm] using hb.bdd_mul (f := K) (c := M) hcont.aestronglyMeasurable
        (ae_of_all _ fun y => hM _ ⟨y,rfl⟩)
  have he : torusConv b (abelKernel r) x = ∫ y, b y*(K y-abelKernel r (x-c)) ∂torusHaar := by
    simp_rw [mul_sub]; rw [integral_sub hi (hb.mul_const _),integral_mul_const,hc,zero_mul,sub_zero]; rfl
  let A := 4*Real.pi*d*tailEnvelope R c x
  by_cases hb0 : b = 0
  · subst b; simp [he]
  have hd0 : 0 ≤ d := by
    obtain ⟨y,hy⟩ : ∃ y, b y ≠ 0 := by simpa [funext_iff] using hb0
    exact dist_nonneg.trans (hs hy)
  have hA : 0 ≤ A := by dsimp [A,tailEnvelope]; positivity
  have hbd (y : Torus) : ‖b y*(K y-abelKernel r (x-c))‖ ≤ ‖b y‖*A := by
    by_cases hy : b y = 0
    · simp [hy]
    rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hxc := hR.trans_le hx
    apply (abelKernel_difference hr hr'.le (hs hy) (hd.trans hx) hxc).trans
    dsimp [A,tailEnvelope]
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (sq_pos_of_pos hxc) (sq_pos_of_pos (by linarith))).mpr
    have hsquare := pow_le_pow_left₀ (show 0 ≤ R+dist x c by positivity) (show R+dist x c ≤ 2*dist x c by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left hsquare (mul_nonneg Real.pi_pos.le hd0)]
  rw [he]
  apply (norm_integral_le_of_norm_le (hb.norm.mul_const A) (ae_of_all _ hbd)).trans_eq
  rw [integral_mul_const]; dsimp [A]; ring

theorem abelAtom_offArc {r R d : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hR : 0 < R)
    (hd : 2*d ≤ R) (hd0 : 0 ≤ d) {b : Torus → ℂ} (hb : Integrable b torusHaar)
    (hc : ∫ y, b y ∂torusHaar = 0) {c : Torus} (hs : Function.support b ⊆ Metric.closedBall c d) :
    (∫ x in {x | R ≤ dist x c}, ‖torusConv b (abelKernel r) x‖ ∂torusHaar) ≤
      (8*Real.pi*d/R)*(∫ y, ‖b y‖ ∂torusHaar) := by
  let M := 4*Real.pi*d*(∫ y, ‖b y‖ ∂torusHaar)
  have hm : 0 ≤ M := by dsimp [M]; positivity
  have hD : MeasurableSet {x : Torus | R ≤ dist x c} := isClosed_le continuous_const (continuous_id.dist continuous_const) |>.measurableSet
  have hi : Integrable (tailEnvelope R c) torusHaar := (tailEnvelope_continuous hR c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK : Integrable (abelKernel r) torusHaar := (abelKernel_continuous hr hr').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x in {x | R ≤ dist x c}, M*tailEnvelope R c x ∂torusHaar :=
      setIntegral_mono_on (hb.integrable_convolution _ hK).norm.integrableOn (hi.const_mul M).integrableOn hD
        (fun x hx => abelAtom_pointwise hr hr' hR hd hb hc hs hx)
    _ ≤ ∫ x, M*tailEnvelope R c x ∂torusHaar :=
      setIntegral_le_integral (hi.const_mul M) (ae_of_all _ fun x => mul_nonneg hm (by unfold tailEnvelope; positivity))
    _ = _ := integral_const_mul ..
    _ ≤ M*(2/R) := mul_le_mul_of_nonneg_left (tailEnvelope_integral hR c) hm
    _ = _ := by dsimp [M]; ring

end Littlewood
