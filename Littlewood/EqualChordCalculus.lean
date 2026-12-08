module

public import Littlewood.DiagramModelLow

@[expose] public section

/-! Time integration for the equal-chord model in Lemma 4.14.
For a chord of length 2x, the square root of the two-term mean is
(t + √(t² + 16x²))/2. Its log has an elementary primitive in t. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams.EqualChord

def halfChord (v : Torus) := ‖1-fourier 1 v‖/2

theorem halfChord_mem (v : Torus) : halfChord v ∈ Icc (0:ℝ) 1 := by
  have h := norm_sub_le (1:ℂ) (fourier 1 v)
  rw [norm_one,norm_character] at h
  exact ⟨div_nonneg (norm_nonneg _) (by norm_num), (div_le_iff₀ (by norm_num)).mpr (by linarith only [h])⟩

theorem halfChord_continuous : Continuous halfChord :=
  (continuous_const.sub (fourier 1).continuous).norm.div_const 2

/-- The time integral of log Y at a fixed half-chord x. -/
def timeIntegral (x : ℝ) :=
  2*log ((1+√(1+16*x^2))/2)-2*√(1+16*x^2)+8*x

theorem log_twoTerm {t x : ℝ} (ht : 0 ≤ t) :
    log (twoTerm (t^2) (2*x) (2*x))=2*log ((t+√(t^2+16*x^2))/2) := by
  have root := twoTerm_sqrt_sum (T := t^2) (a := 2*x) (b := 2*x) (sq_nonneg _)
  rw [sub_self,zero_pow (by decide),add_zero,sqrt_sq ht,
    show (2*x+2*x)^2=16*x^2 by ring,add_comm (√_)] at root
  have nn : 0 ≤ twoTerm (t^2) (2*x) (2*x) := by unfold twoTerm; positivity
  rw [← root,log_sqrt nn]; ring

private theorem time_primitive {x : ℝ} (hx : 0<x) :
    (∫ t in (0:ℝ)..1,2*log ((t+√(t^2+16*x^2))/2))=timeIntegral x := by
  let R (t : ℝ) := √(t^2+16*x^2)
  let B (t : ℝ) := (t+R t)/2
  let F (t : ℝ) := 2*t*log (B t)-2*R t
  have rr (t : ℝ) : 0<t^2+16*x^2 := by positivity
  have rp (t : ℝ) : 0<R t := sqrt_pos.mpr (rr t)
  have ds (t : ℝ) : HasDerivAt R (t/R t) t := by
    convert! (((hasDerivAt_id t).pow 2).add_const (16*x^2)).sqrt (rr t).ne' using 1 <;> simp [R] <;> ring
  have bp (t : ℝ) (ht : 0 ≤ t) : 0<B t := div_pos (add_pos_of_nonneg_of_pos ht (rp t)) (by norm_num)
  have calcF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (2*log (B t)) t := by
    have db := ((hasDerivAt_id t).add (ds t)).div_const 2
    have d := ((((hasDerivAt_id t).const_mul 2).mul (db.log (bp t ht).ne')).sub ((ds t).const_mul 2))
    convert! d using 1
    dsimp [B]; field_simp [(rp t).ne',(add_pos_of_nonneg_of_pos ht (rp t)).ne']; ring
  have cont : ContinuousOn (fun t => 2*log (B t)) (uIcc (0:ℝ) 1) := by
    apply continuousOn_const.mul
    apply ContinuousOn.log (by dsimp [B,R]; fun_prop)
    intro t ht; exact (bp t (by rw [uIcc_of_le zero_le_one] at ht; exact ht.1)).ne'
  change (∫ t in (0:ℝ)..1,2*log (B t))=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => calcF t (by rw [uIcc_of_le zero_le_one] at ht; exact ht.1)) cont.intervalIntegrable]
  have rt : √(16*x^2)=4*x := by rw [show 16*x^2=(4*x)^2 by ring,sqrt_sq (by positivity)]
  simp [F,B,R,timeIntegral,rt]; ring

private theorem chord_nonzero : ∀ᵐ v ∂torusHaar,0<halfChord v := by
  have nz := nonzero_character_ae
  filter_upwards [nz] with v hv
  exact div_pos (norm_pos_iff.mpr hv) (by norm_num)

theorem integral_at_chord {x : ℝ} (hx : 0<x) :
    (∫ t in Ioc (0:ℝ) 1,log (twoTerm (t^2) (2*x) (2*x)))=timeIntegral x := by
  rw [← intervalIntegral.integral_of_le zero_le_one,← time_primitive hx]
  apply intervalIntegral.integral_congr
  intro t ht
  exact log_twoTerm (by rw [uIcc_of_le zero_le_one] at ht; exact ht.1)

/-- Pointwise estimates giving absolute integrability of the two-variable logarithm. -/
theorem log_bounds {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    2*log t-log 2 ≤ log (twoTerm (t^2) (2*x) (2*x)) ∧ twoTerm (t^2) (2*x) (2*x) ≤ 7 := by
  have pos := ht.1
  have small := mul_le_mul ht.2 ht.2 pos.le zero_le_one
  have ax := mul_le_mul hx.2 hx.2 hx.1 zero_le_one
  have sl : √(t^2+16*x^2) ≤ 4.2 := (sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [small,ax]⟩)
  have rt := twoTerm_sqrt_sum (T := t^2) (a := 2*x) (b := 2*x) (sq_nonneg _)
  rw [sub_self,zero_pow (by decide),add_zero,sqrt_sq pos.le,show (2*x+2*x)^2=16*x^2 by ring] at rt
  have lower : t^2/2 ≤ twoTerm (t^2) (2*x) (2*x) := by
    unfold twoTerm; linarith only [sq_nonneg (2*x),sqrt_nonneg ((t^2+(2*x+2*x)^2)*(t^2+(2*x-2*x)^2))]
  have h := log_le_log (by positivity : 0<t^2/2) lower
  rw [log_div (by positivity) (by norm_num),log_pow] at h
  have nn := (by positivity : 0 ≤ t^2/2).trans lower
  have ub : √(twoTerm (t^2) (2*x) (2*x)) ≤ 2.6 := by linarith only [sl,ht.2,rt]
  have sq := pow_le_pow_left₀ (sqrt_nonneg _) ub 2
  rw [sq_sqrt nn] at sq
  exact ⟨h,by linarith only [sq]⟩

def logSignal (t : ℝ) := ∫ v : Torus,log (twoTerm (t^2) (2*halfChord v) (2*halfChord v)) ∂torusHaar

/-- Fubini through the singular corner t = x = 0. -/
theorem signal_integral :
    IntegrableOn logSignal (Ioc (0:ℝ) 1) ∧
    (∫ t in Ioc (0:ℝ) 1,logSignal t)=∫ v,timeIntegral (halfChord v) ∂torusHaar := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let A (z : ℝ × Torus) := log (twoTerm (z.1^2) (2*halfChord z.2) (2*halfChord z.2))
  have m : Measurable A := by dsimp [A,twoTerm,halfChord]; fun_prop
  have lo : Integrable (fun t : ℝ => 2*log t-log 2) μ :=
    ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.const_mul 2).sub (integrable_const _)
  have mem : ∀ᵐ z ∂μ.prod torusHaar,z.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  have bd := mem.mono fun z hz => log_bounds (halfChord_mem z.2) hz
  have upper : ∀ᵐ z ∂μ.prod torusHaar,A z ≤ log 7 := mem.mono fun z hz => by
    have pos := hz.1
    exact log_le_log (by dsimp [twoTerm]; positivity) (log_bounds (halfChord_mem z.2) hz).2
  have i : Integrable A (μ.prod torusHaar) :=
    integrable_of_le_of_le m.aestronglyMeasurable (bd.mono fun z hz => hz.1) upper (lo.comp_fst torusHaar) (integrable_const _)
  refine ⟨i.integral_prod_left,?_⟩
  change (∫ t,∫ v,A (t,v) ∂torusHaar ∂μ)=_
  rw [integral_integral_swap (f := fun t v => A (t,v)) i]
  exact integral_congr_ae (chord_nonzero.mono fun v hv => integral_at_chord hv)

end Littlewood.Diagrams.EqualChord
