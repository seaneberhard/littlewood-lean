module

public import Littlewood.IntervalLayer
public import Littlewood.DiagramBounds
public import Littlewood.Numerics

@[expose] public section

/-! The first, unrestricted part of Lemma 4.15. Integrate (4.8) up to
2V, rescale the two children, then remove the interval background on
[V,2V] before taking V to infinity. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Littlewood.Diagrams

def Diagram.tailCorrection (G : Diagram) : ℝ :=
  G.sqMahler^2/(48*(exp G.band-(exp 2/16-3/20)*G.sqMahler)^2)

private theorem split_layer (G : Diagram) {s : ℝ} (hs : 0<s) :
    G.layer s=G.logLayer s-intervalLayer s :=
  integral_sub (G.integrable_logLayer hs) (intervalLayer_formula hs).1

private theorem scaled_interval {f : ℝ → ℝ} {a b : ℝ} (ha : 0<a) (hab : a ≤ b)
    (mono : ∀ ⦃s t : ℝ⦄,0<s → s ≤ t → f t ≤ f s) :
    IntervalIntegrable f volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]; exact fun x hx y _ hxy => mono (ha.trans_le hx.1) hxy

private theorem intervalLayer_anti {s t : ℝ} (hs : 0<s) (hst : s ≤ t) :
    intervalLayer t ≤ intervalLayer s := by
  apply integral_mono (intervalLayer_formula (hs.trans_le hst)).1 (intervalLayer_formula hs).1
  intro x; unfold kernel
  apply log_le_log (by positivity); apply add_le_add_right
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hs.le.trans hst)) (div_le_div_of_nonneg_left (norm_nonneg _) hs hst) 2

private theorem interval_window {V : ℝ} (hV : 0<V) :
    (∫ s in V..2*V,intervalLayer s) ≤ (4/π)*log 2 := by
  have ord : V ≤ 2*V := by linarith
  have nz : (0:ℝ) ∉ uIcc V (2*V) := by rw [uIcc_of_le ord]; exact fun h => (not_le_of_gt hV) h.1
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume V (2*V) :=
    (continuousOn_inv₀.mono (subset_compl_singleton_iff.mpr nz)).intervalIntegrable
  have bound := intervalIntegral.integral_mono_on ord (scaled_interval hV ord (@intervalLayer_anti)) (hi.const_mul (4/π))
    (fun s hs => (intervalLayer_le (hV.trans_le hs.1)).trans_eq (div_eq_mul_inv ..))
  rw [intervalIntegral.integral_const_mul,integral_inv nz, mul_div_cancel_right₀ _ hV.ne'] at bound
  exact bound

/-- The unrestricted tail estimate. This retains the numerical correction
required in the two borderline wide-diagram cases. -/
theorem Diagram.tail_bisection (G : Diagram) :
    ((G.part 0).tail+(G.part 1).tail)/2 + G.band + G.tailCorrection - (4/π)*log 2 ≤ G.tail := by
  let m := G.sqMahler
  let B := exp G.band-m*exp 2/16
  have hm : 0 ≤ m := (exp_pos _).le
  have bp : 0<B := by
    have env := G.band_envelope (by norm_num : (2:ℝ) ≤ 2)
    have floor := G.scale_floor (by norm_num : (0:ℝ)<2)
    dsimp only [B,m]; linarith only [env,floor]
  let R (s : ℝ) := m^2/(2*s^4*(B+m/s^2)^2)
  have ri : IntegrableOn R (Ioi 2) := tail_quartic_integrable bp hm
  have cor : G.tailCorrection ≤ ∫ s in Ioi (2:ℝ),R s := by
    convert tail_quartic_bound bp hm using 1
    unfold Diagram.tailCorrection B m; ring
  have bound (s : ℝ) (hs : 2 ≤ s) :
      ((G.part 0).logLayer (s/2)+(G.part 1).logLayer (s/2))/4+R s ≤ G.logLayer s := by
    have pos : 0<s := (by norm_num : (0:ℝ)<2).trans_le hs
    apply le_trans _ (G.bisection_at_scale pos)
    apply add_le_add_right
    have cmp : exp (G.logLayer s) ≤ B+m/s^2 := by
      have env := G.band_envelope hs; dsimp only [B,m]; linarith only [env]
    have d : 0<B+m/s^2 := by positivity
    have h := div_le_div_of_nonneg_left (sq_nonneg m) (show 0<2*s^4*exp (G.logLayer s)^2 by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le cmp 2) (by positivity))
    dsimp only [R]; apply h.trans_eq
    change _=(m/(s^2*exp (G.logLayer s)))^2/2; rw [div_pow,mul_pow]; ring
  let D (g : Diagram) (V : ℝ) := ∫ s in (1:ℝ)..V,g.layer s
  let P (g : Diagram) (V : ℝ) := ∫ s in (1:ℝ)..V,g.logLayer s
  let I (V : ℝ) := ∫ s in (1:ℝ)..V,intervalLayer s
  have il (g : Diagram) {a b : ℝ} (ha : 0<a) (hab : a≤b) :=
    scaled_interval ha hab (f := g.logLayer) (fun _ _ hh h => g.logLayer_le hh h)
  have idef (g : Diagram) {V : ℝ} (hv : 1≤V) : D g V=P g V-I V := by
    dsimp only [D,P,I]
    rw [← intervalIntegral.integral_sub (il g zero_lt_one hv) (scaled_interval zero_lt_one hv (@intervalLayer_anti))]
    apply intervalIntegral.integral_congr; intro s hs
    rw [uIcc_of_le hv] at hs; exact split_layer g (zero_lt_one.trans_le hs.1)
  have window (V : ℝ) (hv : 2≤V) :
      (D (G.part 0) V + D (G.part 1) V)/2+G.band+(∫ s in (2:ℝ)..2*V,R s)-
        (4/π)*log 2 ≤ D G (2*V) := by
    have v : 1≤V := by linarith
    have pos : 0<V := by linarith
    have t : 2≤2*V := by linarith
    have tv : V≤2*V := by linarith
    have c (g : Diagram) : IntervalIntegrable (fun s => g.logLayer (s/2)) volume 2 (2*V) :=
      scaled_interval (by norm_num) t fun _ _ hh h => g.logLayer_le (half_pos hh) (by linarith only [h])
    have ir : IntervalIntegrable R volume 2 (2*V) := (intervalIntegrable_iff_integrableOn_Ioc_of_le t).mpr
      (ri.mono_set fun _ h => h.1)
    have h := intervalIntegral.integral_mono_on t (((c (G.part 0)).add (c (G.part 1))).div_const 4 |>.add ir)
      (il G (by norm_num) t) (fun s hs => bound s hs.1)
    have e (g : Diagram) : (∫ s in (2:ℝ)..2*V,g.logLayer (s/2))=2*P g V := by
      rw [intervalIntegral.integral_comp_div _ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num [P,smul_eq_mul]
    change (∫ s in (2:ℝ)..2*V,((G.part 0).logLayer (s/2)+(G.part 1).logLayer (s/2))/4+R s) ≤ _ at h
    rw [intervalIntegral.integral_add (f := fun s => ((G.part 0).logLayer (s/2)+(G.part 1).logLayer (s/2))/4)
      (((c (G.part 0)).add (c (G.part 1))).div_const 4) ir,intervalIntegral.integral_div,
      intervalIntegral.integral_add (c (G.part 0)) (c (G.part 1)),e,e] at h
    have join := intervalIntegral.integral_add_adjacent_intervals (il G zero_lt_one (by norm_num : (1:ℝ)≤2)) (il G (by norm_num) t)
    change (∫ s in (1:ℝ)..2,G.logLayer s)+_ = P G (2*V) at join
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)] at join
    have ib := intervalIntegral.integral_add_adjacent_intervals (scaled_interval zero_lt_one v (@intervalLayer_anti))
      (scaled_interval pos tv (@intervalLayer_anti))
    change I V+_ = I (2*V) at ib
    rw [idef _ v,idef _ v,idef _ (by linarith)]
    change _ + (∫ s in Ioc (1:ℝ) 2,G.logLayer s) + _ - _ ≤ _
    linarith only [h,join,ib,interval_window pos]
  have lim (g : Diagram) : Tendsto (D g) atTop (𝓝 g.tail) := by
    have i : IntegrableOn g.layer (Ioi 0) := g.layer_energy.1.integral_prod_right
    exact intervalIntegral_tendsto_integral_Ioi 1 (i.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))) tendsto_id
  have twice : Tendsto (fun V : ℝ => 2*V) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have rlim := intervalIntegral_tendsto_integral_Ioi 2 ri twice
  have endpt := le_of_tendsto_of_tendsto
    ((((((lim (G.part 0)).add (lim (G.part 1))).div_const 2).add_const G.band).add rlim).sub_const ((4/π)*log 2))
    ((lim G).comp twice) ((eventually_ge_atTop (2:ℝ)).mono window)
  linarith only [endpt,cor]

/-- Numerical closing step of Lemma 4.15, with the actual Mahler
measure and compact-band integral. -/
theorem Diagram.band_margin_of_thresholds (G : Diagram)
    (threshold : 2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler)) :
    (4/π)*log 2 < G.band+G.tailCorrection := by
  let c := exp 2/16-3/20
  have ec : exp 2=exp 1*exp 1 := by rw [← exp_add]; norm_num
  have hc : (0.31:ℝ) ≤ c := by
    dsimp [c]; rw [ec]; nlinarith only [exp_one_gt_d9,sq_nonneg (exp 1-2.7182818283)]
  have mu := G.one_le_sqMahler
  have env := G.band_envelope (by norm_num : (2:ℝ) ≤ 2)
  have floor := G.scale_floor (by norm_num : (0:ℝ)<2)
  have den : 0<exp G.band-c*G.sqMahler := by
    dsimp [c]; linarith only [env,floor,mu]
  have corr : 0 ≤ G.tailCorrection := by unfold Diagram.tailCorrection; positivity
  have ⟨big,small,mid⟩ := bisection_margins
  by_cases high : 2.42 ≤ exp G.band
  · have hj := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2.42)).mpr high
    linarith only [hj,big,corr]
  have comparison (m : ℝ) (hm : 0 ≤ m) (hmu : m ≤ G.sqMahler) :
      m^2/(48*(2.42-0.31*m)^2) ≤ G.tailCorrection := by
    have dd : exp G.band-c*G.sqMahler ≤ 2.42-0.31*m :=
      sub_le_sub (le_of_not_ge high) (mul_le_mul hc hmu hm ((by norm_num : (0:ℝ) ≤ 0.31).trans hc))
    have ratio := div_le_div_of_nonneg_left (sq_nonneg m)
      (mul_pos (by norm_num : (0:ℝ)<48) (sq_pos_of_pos den))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ den.le dd 2) (by norm_num : (0:ℝ)≤48))
    exact ratio.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hmu 2) (by positivity))
  rcases threshold with h|⟨h,m⟩
  · have hj := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2.408)).mpr h
    linarith only [hj,small,comparison 1 (by norm_num) mu]
  · have hj := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2.395)).mpr h
    linarith only [hj,mid,comparison 1.8 (by norm_num) m]

/-- Only the compact band estimate remains in the wide bisection step. -/
theorem wideBisection_of_band (wide : ∀ G : Diagram,G.Wide →
    (4/π)*log 2 ≤ G.band+G.tailCorrection) : WideBisectionBound := by
  intro G hw
  linarith only [wide G hw,G.tail_bisection]

theorem exact_gap_of_band_bounds (gr : PrimeGreenRuzsa) (simple : SimpleRayBounds) (low : WideLowBound)
    (wide : ∀ G : Diagram,G.Wide → (4/π)*log 2 ≤ G.band+G.tailCorrection) : ExactGap :=
  exact_gap_of_scale_bounds gr simple low (wideBisection_of_band wide)

theorem exact_gap_of_band_thresholds (gr : PrimeGreenRuzsa) (simple : SimpleRayBounds) (low : WideLowBound)
    (wide : ∀ G : Diagram,G.Wide →
      2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler)) : ExactGap :=
  exact_gap_of_band_bounds gr simple low fun G h => (G.band_margin_of_thresholds (wide G h)).le

end Littlewood.Diagrams
