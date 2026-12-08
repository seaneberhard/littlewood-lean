module

public import Littlewood.DiagramScaleComparison
public import Littlewood.QuadratureMargins

@[expose] public section

/-! The two-point estimate (4.9) for a diagram. The two scales are the
geometric means of time on [1,3/2] and [3/2,2]. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams

private def slopeWeight (a t : ℝ) := a^2/(t^2+a^2)

private theorem weight_bounds (a : ℝ) {t : ℝ} (ht : 0<t) :
    0 ≤ slopeWeight a t ∧ slopeWeight a t ≤ 1 := by
  unfold slopeWeight
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith only [sq_nonneg t])⟩

/-- A supporting line for the layer kernel as a function of log time. -/
private theorem kernel_support (c : ℝ) {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    kernel c t+(2*(log t-log s))*slopeWeight c t ≤ kernel c s := by
  let w := slopeWeight c t
  have wb := weight_bounds c ht
  have vpos : 0<(t/s)^2 := by positivity
  have j := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := (t/s)^2) zero_lt_one vpos
    (sub_nonneg.mpr wb.2) wb.1 (show 1-w+w=1 by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one,log_pow,Nat.cast_ofNat,log_div ht.ne' hs.ne'] at j
  have factor : (1+(c/s)^2)=(1+(c/t)^2)*(1-w+w*(t/s)^2) := by
    dsimp [w,slopeWeight]; field_simp [ht.ne',hs.ne',show t^2+c^2 ≠ 0 by positivity]; ring
  have first : 0<1+(c/t)^2 := by positivity
  have second : 0<1-w+w*(t/s)^2 := pos_of_mul_pos_right (factor ▸ (by positivity : 0<1+(c/s)^2)) first.le
  unfold kernel; rw [factor,log_mul first.ne' second.ne']; linarith only [j]

private theorem Diagram.layer_support (G : Diagram) {t : ℝ} (ht : 0<t) :
    ∃ m : ℝ, ∀ s : ℝ, 0<s → G.logLayer t+(log t-log s)*m ≤ G.logLayer s := by
  let w (x : UnitAddTorus Bool) := slopeWeight ‖G.eval x‖ t
  have wm : Measurable w := by dsimp [w,slopeWeight]; fun_prop
  have wi : Integrable w (productHaar Bool) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) wm.aestronglyMeasurable
    exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_bounds _ ht).1]; exact (weight_bounds _ ht).2
  refine ⟨2*∫ x,w x ∂productHaar Bool,?_⟩
  intro s hs
  have h := integral_mono ((G.integrable_logLayer ht).fun_add (wi.const_mul (2*(log t-log s))))
    (G.integrable_logLayer hs) (fun x => kernel_support ‖G.eval x‖ ht hs)
  rw [integral_add (G.integrable_logLayer ht) (wi.const_mul _),integral_const_mul] at h
  change G.logLayer t+(2*(log t-log s))*(∫ x,w x ∂productHaar Bool) ≤ G.logLayer s at h
  linarith only [h]

private theorem Diagram.window_integrable (G : Diagram) {a b : ℝ} (ha : 0<a) (hab : a ≤ b) :
    IntervalIntegrable G.logLayer volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Integrable.mono' (integrable_const (G.logLayer a)) G.logLayer_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G.logLayer s from integral_nonneg fun x => kernel_nonneg ‖G.eval x‖ s)]
  exact G.logLayer_le ha hs.1.le

private theorem Diagram.window_jensen (G : Diagram) {a b t : ℝ} (ha : 0<a) (hab : a ≤ b) (ht : 0<t)
    (moment : (∫ s in a..b, log s)=(b-a)*log t) :
    (b-a)*G.logLayer t ≤ ∫ s in a..b,G.logLayer s := by
  obtain ⟨m,support⟩ := G.layer_support ht
  have logs := intervalIntegral.intervalIntegrable_log' (a := a) (b := b)
  have corr := (intervalIntegrable_const (b := b) (a := a) (c := log t)).sub logs
  have both := intervalIntegrable_const (c := G.logLayer t) |>.add (corr.mul_const m)
  have h := intervalIntegral.integral_mono_on hab both (G.window_integrable ha hab)
    (fun s hs => support s (ha.trans_le hs.1))
  rw [intervalIntegral.integral_add intervalIntegrable_const (corr.mul_const m),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub intervalIntegrable_const logs,
    intervalIntegral.integral_const,intervalIntegral.integral_const,moment] at h
  simpa only [smul_eq_mul,sub_self,zero_mul,add_zero] using h

/-- The exponential of the band integral dominates the geometric mean of
the two pointwise signals, at the precise quadrature times in (4.9). -/
theorem Diagram.band_two_scales (G : Diagram) :
    sqrt (exp (G.logLayer (Quadrature.time false))*exp (G.logLayer (Quadrature.time true))) ≤ exp G.band := by
  have t₁ : 0<Quadrature.time false := by dsimp [Quadrature.time]; positivity
  have t₂ : 0<Quadrature.time true := by dsimp [Quadrature.time]; positivity
  have l₁ : log (Quadrature.time false)=3*log 3-3*log 2-1 := by
    change log (27/(8*exp 1))=_
    rw [log_div (by norm_num) (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,
      show (27:ℝ)=3^3 by norm_num, show (8:ℝ)=2^3 by norm_num, log_pow, log_pow]; norm_num; ring
  have l₂ : log (Quadrature.time true)=7*log 2-3*log 3-1 := by
    change log (128/(27*exp 1))=_
    rw [log_div (by norm_num) (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,
      show (128:ℝ)=2^7 by norm_num, show (27:ℝ)=3^3 by norm_num, log_pow, log_pow]; norm_num; ring
  have middle : log (3/2:ℝ)=log 3-log 2 := log_div (by norm_num) (by norm_num)
  have h₁ := G.window_jensen (a := 1) (b := 3/2) zero_lt_one (by norm_num) t₁ (by rw [integral_log,l₁,middle,log_one]; ring)
  have h₂ := G.window_jensen (a := 3/2) (b := 2) (by norm_num) (by norm_num) t₂ (by rw [integral_log,l₂,middle]; ring)
  have split : (∫ s in (1:ℝ)..3/2,G.logLayer s)+(∫ s in (3/2:ℝ)..2,G.logLayer s)=G.band := by
    rw [intervalIntegral.integral_add_adjacent_intervals (G.window_integrable (by norm_num) (by norm_num))
      (G.window_integrable (by norm_num) (by norm_num)),intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]; rfl
  rw [← exp_add,← exp_half]; apply exp_le_exp.mpr; linarith only [h₁,h₂,split]

/-- The two-scale floor reaches the weaker band threshold already at
squared Mahler measure 2.95 and the stronger one at 3. -/
theorem Diagram.band_mahler_cutoffs (G : Diagram) :
    (2.95 ≤ G.sqMahler → 2.395 ≤ exp G.band) ∧ (3 ≤ G.sqMahler → 2.408 ≤ exp G.band) := by
  have time_floor (i : Bool) {m : ℝ} (hm : m ≤ G.sqMahler) (mp : 0 ≤ m) :
      1+m/(if i then 3.042 else 1.542) ≤ exp (G.logLayer (Quadrature.time i)) := by
    have tp : 0<Quadrature.time i := by cases i <;> dsimp [Quadrature.time] <;> positivity
    have q := div_le_div_of_nonneg_left mp (sq_pos_of_pos tp) (Quadrature.time_sq_upper i)
    have r := div_le_div_of_nonneg_right hm (sq_nonneg (Quadrature.time i))
    exact (add_le_add_right (q.trans r) 1).trans (G.scale_floor tp)
  have lower {m : ℝ} (hm : m ≤ G.sqMahler) (mp : 0 ≤ m) :
      sqrt ((1+m/1.542)*(1+m/3.042)) ≤ exp G.band := by
    have a := time_floor false hm mp
    have b := time_floor true hm mp
    exact (sqrt_le_sqrt (mul_le_mul a b (by dsimp; positivity) (exp_pos _).le)).trans G.band_two_scales
  constructor <;> intro hm
  · exact (le_sqrt_of_sq_le (by norm_num : (2.395:ℝ)^2 ≤ (1+2.95/1.542)*(1+2.95/3.042))).trans (lower hm (by norm_num))
  · exact (le_sqrt_of_sq_le (by norm_num : (2.408:ℝ)^2 ≤ (1+3/1.542)*(1+3/3.042))).trans (lower hm (by norm_num))

/-- A certified lower bound at each of the two times gives the strict
threshold used in the direct, boosted cases of Lemma 4.15. -/
theorem Diagram.band_of_two_certificates (G : Diagram) (equal : Bool)
    (h : ∀ i : Bool, Quadrature.correctedZeta equal true i ≤ exp (G.logLayer (Quadrature.time i))) :
    (if equal then (2.408:ℝ) else 2.395) < exp G.band := by
  have p := Quadrature.eight_node_margins equal true
  exact (p.trans_le (sqrt_le_sqrt (mul_le_mul (h false) (h true) (Quadrature.correctedZeta_nonneg ..) (exp_pos _).le))).trans_le G.band_two_scales

end Littlewood.Diagrams
