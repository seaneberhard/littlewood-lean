module

public import Littlewood.EqualChordLower
public import Littlewood.EqualChordInterval
public import Littlewood.DiagramFaceRemainder

@[expose] public section

/-! The equal-chord case completes Lemma 4.14. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams
namespace EqualChord

private theorem point_bounds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    logSignal t+t^2/50-intervalUpper t ≤ equalChordLowIntegrand t ∧
    equalChordLowIntegrand t ≤ log 8 := by
  let T := t^2
  have tp : 0<T := sq_pos_of_pos ht.1
  have tu : T ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1.le ht.2 2
  let D (v : Torus) := T+4*‖1-fourier 1 v‖^2
  let A := exp (logSignal t)
  let L := (T+8+√(T*(T+16)))/2
  have ap : 0<A := exp_pos _
  have lp : 0<L := by dsimp only [L]; positivity
  have dl : T ≤ L := by dsimp only [L]; linarith only [tu,sqrt_nonneg (T*(T+16))]
  have sl : √(T*(T+16)) ≤ 5 := sqrt_le_iff.mpr ⟨by norm_num,by
    have h := mul_le_mul tu (add_le_add_left tu 16) (by positivity : 0 ≤ T+16) zero_le_one
    nlinarith only [h]⟩
  have lu : L ≤ 7 := by dsimp only [L]; linarith only [tu,sl]
  have dc : Continuous D := by dsimp [D]; fun_prop
  have dp (v : Torus) : 0<D v := by dsimp only [D]; positivity
  have dg : finiteLog torusHaar D :=
    ⟨.of_forall dp,(dc.log fun v => (dp v).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  have gm : geometricMean torusHaar D=L := by
    have m := Quadrature.log_mean_affine_chord tp (by norm_num : (0:ℝ) ≤ 4)
    norm_num only [show (2:ℝ)*4=8 by norm_num,show (4:ℝ)*4=16 by norm_num] at m
    rw [geometricMean,if_pos dg,show (∫ v,log (D v) ∂torusHaar)=log L from m,exp_log lp]
  let Y (v : Torus) := twoTerm T (2*halfChord v) (2*halfChord v)
  have yc : Continuous Y := by dsimp [Y,twoTerm,halfChord]; fun_prop
  have yp (v : Torus) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have ai : Integrable (fun v => log (Y v)) torusHaar :=
    (yc.log fun v => (yp v).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have au : A ≤ 7 := by
    apply (le_log_iff_exp_le (by norm_num : (0:ℝ)<7)).mp
    change (∫ v,log (Y v) ∂torusHaar) ≤ _
    exact (integral_mono ai (integrable_const (log 7)) (fun v => log_le_log (yp v) (log_bounds (halfChord_mem v) ht).2)).trans_eq (by simp)
  have dg' (v : Torus) : T+(‖1-fourier 1 v‖+‖1-fourier 1 v‖)^2=D v := by dsimp only [D]; ring
  have bmean : exp (∫ v,log (T/D v) ∂torusHaar)=T/L := by
    have eq := circle_mean_after_rotation id (MeasurePreserving.id torusHaar) (continuous_const.div dc (fun v => (dp v).ne'))
      (fun v => div_pos tp (dp v))
    change geometricMean torusHaar (fun v => T/D v)=exp (∫ v,log (T/D v) ∂torusHaar) at eq
    rw [← eq,ratio_circle_mean dc dp tp,gm]
  have val : equalChordLowIntegrand t=log (A+T/L)-intervalLayer t⁻¹ := by
    unfold equalChordLowIntegrand; change log (_+exp (∫ v,log (T/(T+_)) ∂torusHaar))-_ = _
    simp_rw [dg',bmean]
    have chord (v : Torus) : 2*halfChord v=‖1-fourier 1 v‖ := by dsimp [halfChord]; ring
    dsimp only [A,logSignal,T]; simp_rw [chord]
  have frac : T/49 ≤ (T/L)/A := by
    rw [div_div]; exact div_le_div_of_nonneg_left tp.le (mul_pos lp ap) (by
      have h := mul_le_mul lu au ap.le (by norm_num : (0:ℝ) ≤ 7)
      linarith only [h])
  have p : 0<1+T/49 := by positivity
  have inv := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at inv
  have step : T/50 ≤ 1-(1+T/49)⁻¹ := by
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,← one_div,div_le_iff₀ p]
    have sq := mul_le_mul_of_nonneg_left tu tp.le
    nlinarith only [sq]
  have gain := log_le_log p (add_le_add_right frac 1)
  have factor : A+T/L=A*(1+(T/L)/A) := by field_simp
  have lg : logSignal t+T/50 ≤ log (A+T/L) := by
    rw [factor,log_mul ap.ne' (by positivity),(show log A=logSignal t from log_exp _)]
    linarith only [step,inv,gain]
  have iu := interval_upper ht
  have nn : 0 ≤ intervalLayer t⁻¹ := integral_nonneg (fun _ => log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
  have top := log_le_log (add_pos ap (div_pos tp lp)) (add_le_add au ((div_le_one lp).mpr dl))
  rw [val]; exact ⟨by linarith only [lg,iu],by norm_num at top; linarith only [top,nn]⟩

end EqualChord
open EqualChord

/-- Combining the three integrated bounds gives the rational lower bound 433/6000. -/
theorem equalChordLow_integral_bound :
    (433/6000:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,equalChordLowIntegrand t := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let B (t : ℝ) := t^2/50
  have bc : Continuous B := by dsimp [B]; fun_prop
  have jc : Continuous intervalUpper := by unfold intervalUpper; fun_prop
  let f (t : ℝ) := logSignal t+B t-intervalUpper t
  have fi : Integrable f μ := (signal_integral.1.add (bc.intervalIntegrable ..).1).sub (jc.intervalIntegrable ..).1
  have mem := ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc
  have lower : ∀ᵐ t ∂μ,f t ≤ equalChordLowIntegrand t := mem.mono fun t ht => (point_bounds ht).1
  have upper : ∀ᵐ t ∂μ,equalChordLowIntegrand t ≤ log 8 := mem.mono fun t ht => (point_bounds ht).2
  have ei := integrable_of_le_of_le equalChord_measurable.aestronglyMeasurable lower upper fi (integrable_const _)
  have l := integral_mono_ae fi ei lower
  have area : (∫ t,B t ∂μ)=1/150 := by
    change (∫ t in Ioc (0:ℝ) 1,t^2/50)=_
    rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_div,integral_pow]; norm_num
  change (∫ t,logSignal t+B t-intervalUpper t ∂μ) ≤ _ at l
  rw [integral_sub (μ := μ) (f := fun t => logSignal t+B t) (g := intervalUpper) (signal_integral.1.add (bc.intervalIntegrable ..).1) (jc.intervalIntegrable ..).1,
    integral_add (μ := μ) (f := logSignal) (g := B) signal_integral.1 (bc.intervalIntegrable ..).1,area] at l
  change (433/6000:ℝ) ≤ ∫ t,equalChordLowIntegrand t ∂μ
  linarith only [l,signal_lower,intervalUpper_integral]

theorem equalChordLowEstimate_proved : EqualChordLowEstimate :=
  (by norm_num : (1/14:ℝ)<433/6000).trans_le equalChordLow_integral_bound

/-- Every wide diagram gains at least 31/42000 beyond 1/14 on (0,1]. -/
theorem Diagram.wide_low_bound (G : Diagram) (wide : G.Wide) : 433/6000 ≤ G.low := by
  obtain ⟨m,mahler,bound⟩ := G.wide_model_floors wide
  have large (h : 1.8 ≤ G.sqMahler) :=
    (show (433/6000:ℝ) ≤ 1/14+0.0075 by norm_num).trans (G.low_of_large_mahler h).le
  cases m with
  | chordOne => exact large (FaceModel.chordOne_maximum.trans mahler)
  | complementary =>
    exact large ((show (1.8:ℝ) ≤ 2 by norm_num).trans (FaceModel.complementary_maximum.trans mahler))
  | equalChords => exact equalChordLow_integral_bound.trans (equalChord_low_bound G bound)

/-- Lemma 4.14 with an explicit uniform margin. -/
theorem wideLowBound_proved : WideLowBound :=
  ⟨31/42000,by norm_num,fun G wide =>
    (by norm_num : (1/14:ℝ)+31/42000=433/6000).le.trans (G.wide_low_bound wide)⟩

end Littlewood.Diagrams
