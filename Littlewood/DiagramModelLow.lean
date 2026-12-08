module

public import Littlewood.DiagramModelComparison

@[expose] public section

/-! For the low-scale estimate only the equal-chord model remains.
Its integrand depends solely on the standard circle measure. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Classical
namespace Littlewood.Diagrams

set_option maxHeartbeats 800000 in
theorem FaceModel.chordOne_maximum : 1.8 ≤ FaceModel.chordOne.squaredMaximum := by
  let f (v : Torus) := max ‖1-fourier 1 v‖ 1
  have fp (v : Torus) : 0<f v := zero_lt_one.trans_le (le_max_right ..)
  have fc : Continuous f := by dsimp [f]; fun_prop
  have it := (fc.log fun v => (fp v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have good : finiteLog torusHaar (fun v => f v^2) := ⟨.of_forall fun v => sq_pos_of_pos (fp v),
    by simpa only [log_pow,Nat.cast_ofNat] using it.const_mul 2⟩
  have mean : geometricMean torusHaar (fun v => f v^2)=exp (2*∫ v,log (f v) ∂torusHaar) := by
    rw [geometricMean,if_pos good]; simp only [log_pow,Nat.cast_ofNat,integral_const_mul]
  change 1.8 ≤ geometricMean torusHaar (fun v => f v^2)
  rw [mean]; apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<1.8)).mp
  have h := log_le_log (by norm_num : (0:ℝ)<1.8^3) (by norm_num : (1.8:ℝ)^3 ≤ 6)
  rw [log_pow] at h; norm_num only [Nat.cast_ofNat] at h
  have l : log 6/6 ≤ ∫ v,log (f v) ∂torusHaar := chord_log_max_one
  linarith only [h,l]

theorem FaceModel.complementary_maximum : 2 ≤ FaceModel.complementary.squaredMaximum := by
  apply le_circle_mean (f := fun v : Torus => (max ‖1-fourier 1 v‖ ‖1+fourier 1 v‖)^2) (by fun_prop) (by norm_num)
  intro v
  have e := complementary_chord_squares (fourier 1 v) (norm_character ..)
  have a := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖1-fourier 1 v‖ ‖1+fourier 1 v‖) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖1-fourier 1 v‖ ‖1+fourier 1 v‖) 2
  linarith only [e,a,b]

/-- The equal-chord comparison in Lemma 4.14, in the time normalization of the paper. -/
def equalChordLowIntegrand (t : ℝ) : ℝ :=
  let a (v : Torus) := ‖1-fourier 1 v‖
  log (exp (∫ v,log (twoTerm (t^2) (a v) (a v)) ∂torusHaar)+
    exp (∫ v,log (t^2/(t^2+(a v+a v)^2)) ∂torusHaar)) - intervalLayer t⁻¹

/-- A single numerical inequality with no diagram parameters. -/
def EqualChordLowEstimate : Prop := 1/14 < ∫ t in Ioc (0:ℝ) 1,equalChordLowIntegrand t

private theorem equalChord_measurable : Measurable equalChordLowIntegrand := by
  let B (t : ℝ) (v : Torus) := log (twoTerm (t^2) ‖1-fourier 1 v‖ ‖1-fourier 1 v‖)
  let D (t : ℝ) (v : Torus) := log (t^2/(t^2+(‖1-fourier 1 v‖+‖1-fourier 1 v‖)^2))
  have b : Measurable (Function.uncurry B) := by dsimp [Function.uncurry,B,twoTerm]; fun_prop
  have d : Measurable (Function.uncurry D) := by dsimp [Function.uncurry,D]; fun_prop
  have i : Measurable intervalLayer := by
    let K (t : ℝ) (v : UnitAddTorus Bool) := kernel ‖intervalModel v‖ t
    have m : Measurable (Function.uncurry K) := by dsimp [Function.uncurry,K,kernel,intervalModel]; fun_prop
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_log.comp ((measurable_exp.comp b.stronglyMeasurable.integral_prod_right'.measurable).add
    (measurable_exp.comp d.stronglyMeasurable.integral_prod_right'.measurable))).sub (i.comp measurable_inv)

private theorem equalChord_at_pos {t : ℝ} (ht : 0<t) :
    let m := FaceModel.equalChords
    equalChordLowIntegrand t=log (m.signal (t^2)+m.remainder (t^2))-intervalLayer t⁻¹ ∧
    t^2/2 ≤ m.signal (t^2)+m.remainder (t^2) := by
  intro m
  let a (v : Torus) := ‖1-fourier 1 v‖
  let Y (v : Torus) := twoTerm (t^2) (a v) (a v)
  let U (v : Torus) := t^2/(t^2+(a v+a v)^2)
  have yc : Continuous Y := by dsimp [Y,a,twoTerm]; fun_prop
  have uc : Continuous U := by dsimp [U,a]; fun_prop (disch := intros; positivity)
  have yp (v : Torus) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have up (v : Torus) : 0<U v := by dsimp [U]; positivity
  have y := circle_mean_after_rotation id (MeasurePreserving.id torusHaar) yc yp
  have u := circle_mean_after_rotation id (MeasurePreserving.id torusHaar) uc up
  change geometricMean torusHaar Y=_ at y; change geometricMean torusHaar U=_ at u
  change _=log (geometricMean torusHaar Y+geometricMean torusHaar U)-_ ∧ _ ≤ geometricMean torusHaar Y+geometricMean torusHaar U
  constructor
  · rw [y,u]; rfl
  · apply (le_circle_mean yc (by positivity : 0<t^2/2) ?_).trans (le_add_of_nonneg_right (circle_geometricMean_nonneg _))
    intro v; dsimp [Y,twoTerm]
    linarith only [sq_nonneg (a v),sqrt_nonneg ((t^2+(a v+a v)^2)*(t^2+(a v-a v)^2))]

private theorem equalChord_low_bound (G : Diagram)
    (bound : ∀ {T : ℝ}, 0<T → FaceModel.equalChords.signal T+FaceModel.equalChords.remainder T ≤ G.regularizedMahler T) :
    (∫ t in Ioc (0:ℝ) 1,equalChordLowIntegrand t) ≤ G.low := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let lower (t : ℝ) := 2*log t-log 2-(4/π)*t
  have ml := ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc
  have li : Integrable lower μ :=
    (((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.const_mul 2).sub (integrable_const _)).sub
      ((continuous_id.const_mul (4/π)).intervalIntegrable (μ := volume) 0 1).1
  have full : IntegrableOn G.layer (Ioi 0) := G.layer_energy.1.integral_prod_right
  have gi : Integrable G.layer μ := full.mono_set (fun _ ht => ht.1)
  have cmp (t : ℝ) (ht : 0<t) : lower t ≤ equalChordLowIntegrand t ∧ equalChordLowIntegrand t ≤ G.layer t := by
    have e := equalChord_at_pos ht
    have tp : 0<t^2/2 := by positivity
    have pos := tp.trans_le e.2
    have l := log_le_log tp e.2
    rw [log_div (by positivity) (by norm_num),log_pow] at l
    have upper := intervalLayer_le (inv_pos.mpr ht)
    rw [div_inv_eq_mul] at upper
    have g := log_le_log pos (bound (sq_pos_of_pos ht))
    rw [G.regularizedMahler_sq ht,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at g
    rw [e.1,Diagram.layer,integral_sub (G.integrable_logLayer ht) (intervalLayer_formula ht).1]
    change lower t ≤ _ ∧ _ ≤ G.logLayer t-intervalLayer t
    dsimp only [lower]; norm_num only [Nat.cast_ofNat] at l g
    exact ⟨by linarith only [l,upper],by linarith only [g,intervalLayer_reciprocal ht]⟩
  have lo : ∀ᵐ t ∂μ,lower t ≤ equalChordLowIntegrand t := ml.mono fun t ht => (cmp t ht.1).1
  have hi : ∀ᵐ t ∂μ,equalChordLowIntegrand t ≤ G.layer t := ml.mono fun t ht => (cmp t ht.1).2
  exact integral_mono_ae (integrable_of_le_of_le equalChord_measurable.aestronglyMeasurable lo hi li gi) gi hi

/-- The full wide-diagram low-scale estimate follows from just the fixed
equal-chord integral. Both other model cases are unconditional. -/
theorem wide_low_of_equal_chord (numeric : EqualChordLowEstimate) : WideLowBound := by
  let c := (∫ t in Ioc (0:ℝ) 1,equalChordLowIntegrand t)-1/14
  have cp : 0<c := sub_pos.mpr numeric
  refine ⟨min c 0.0075,lt_min cp (by norm_num),?_⟩
  intro G wide
  obtain ⟨m,mahler,bound⟩ := G.wide_model_floors wide
  have large (h : 1.8 ≤ G.sqMahler) := (add_le_add_right (min_le_right c 0.0075) (1/14)).trans (G.low_of_large_mahler h).le
  cases m with
  | chordOne => exact large (FaceModel.chordOne_maximum.trans mahler)
  | complementary => exact large ((show (1.8:ℝ) ≤ 2 by norm_num).trans (FaceModel.complementary_maximum.trans mahler))
  | equalChords =>
    have p := equalChord_low_bound G bound
    have e : 1/14+c ≤ G.low := by dsimp only [c]; linarith only [p]
    exact (add_le_add_right (min_le_left ..) _).trans e

end Littlewood.Diagrams
