module

public import Littlewood.SimpleRayException
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

/-! The circle integral for the mixed chord and monomial case of Lemma 4.14. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood.Diagrams

private def clippedLog (x : ℝ) := log (max (2*sin x) 1)

private theorem clippedLog_cont : Continuous clippedLog :=
  ((continuous_const.mul continuous_sin).max continuous_const).log fun x =>
    (zero_lt_one.trans_le (le_max_right (2*sin x) 1)).ne'

private theorem chord_trapezoid {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<π) :
    (b-a)*(log (2*sin a)+log (2*sin b))/2 ≤ ∫ x in a..b,clippedLog x := by
  let fa := log (2*sin a)
  let fb := log (2*sin b)
  let L (x : ℝ) := ((b-x)*fa+(x-a)*fb)/(b-a)
  have bn := (sub_pos.mpr hab).ne'
  have affine (x) : L x = x*((fb-fa)/(b-a))+(b*fa-a*fb)/(b-a) := by dsimp [L]; ring
  have li : Continuous L := by dsimp [L]; fun_prop
  have area : (∫ x in a..b,L x)=(b-a)*(fa+fb)/2 := by
    simp_rw [affine]
    rw [intervalIntegral.integral_add (f := fun x : ℝ => x*((fb-fa)/(b-a))) (g := fun _ => (b*fa-a*fb)/(b-a)) ((continuous_id.mul_const _).intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
    field_simp [bn]; ring
  rw [← area]
  apply intervalIntegral.integral_mono_on hab.le (li.intervalIntegrable ..) (clippedLog_cont.intervalIntegrable ..)
  intro x hx
  let w := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have wp : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have wv : w+v=1 := by dsimp [w,v]; field_simp; ring
  have mid : w*a+v*b=x := by dsimp [w,v]; field_simp; ring
  have ap := sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have bp := sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have p : 0<w*(2*sin a)+v*(2*sin b) := by
    rcases wp.eq_or_lt with z|wpos
    · have hv : v=1 := by linarith only [z,wv]
      rw [← z,hv,zero_mul,one_mul,zero_add]; positivity
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have sc := strictConcaveOn_sin_Icc.concaveOn.2 (x := a) (y := b) ⟨ha.le,(hab.trans hb).le⟩
    ⟨(ha.trans hab).le,hb.le⟩ wp vp wv
  simp only [smul_eq_mul,mid] at sc
  have lc := strictConcaveOn_log_Ioi.concaveOn.2 (x := 2*sin a) (y := 2*sin b)
    (show 0<2*sin a by positivity) (show 0<2*sin b by positivity) wp vp wv
  simp only [smul_eq_mul] at lc
  have upper : w*(2*sin a)+v*(2*sin b) ≤ max (2*sin x) 1 :=
    (show _ ≤ 2*sin x by linarith only [sc]).trans (le_max_left ..)
  change L x ≤ _
  rw [show L x=w*fa+v*fb by dsimp [L,w,v]; ring]
  exact lc.trans (log_le_log p upper)

/-- The mean log maximum of a chord and one is at least log(6)/6. -/
theorem chord_log_max_one :
    log 6/6 ≤ ∫ v : Torus,log (max ‖1-fourier 1 v‖ 1) ∂torusHaar := by
  rw [chord_distribution (fun t => log (max t 1)),le_div_iff₀ pi_pos]
  change log 6/6*π ≤ ∫ x in (0:ℝ)..π,clippedLog x
  have int (a b : ℝ) : IntervalIntegrable clippedLog volume a b := clippedLog_cont.intervalIntegrable ..
  have lower := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := clippedLog)
    (by positivity : 0 ≤ π/6) (fun x => log_nonneg (le_max_right ..))
  have t₁ := chord_trapezoid (a := π/6) (b := π/3) (by positivity) (by linarith only [pi_pos]) (by linarith only [pi_pos])
  have t₂ := chord_trapezoid (a := π/3) (b := π/2) (by positivity) (by linarith only [pi_pos]) (by linarith only [pi_pos])
  have l₁ : log (2*sin (π/6))=0 := by rw [sin_pi_div_six]; norm_num
  have l₂ : log (2*sin (π/3))=log 3/2 := by rw [sin_pi_div_three,show 2*(√3/2)=√3 by ring,log_sqrt (by norm_num)]
  have l₃ : log (2*sin (π/2))=log 2 := by simp
  rw [l₁,l₂] at t₁; rw [l₂,l₃] at t₂
  have fold := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) clippedLog π
  simp only [clippedLog,sin_pi_sub] at fold
  change (∫ x in (0:ℝ)..π/2,clippedLog x)=∫ x in π-π/2..π-0,clippedLog x at fold
  rw [show π-π/2=π/2 by ring,sub_zero] at fold
  have j₁ := intervalIntegral.integral_add_adjacent_intervals (int 0 (π/6)) (int (π/6) (π/3))
  have j₂ := intervalIntegral.integral_add_adjacent_intervals (int 0 (π/3)) (int (π/3) (π/2))
  have j₃ := intervalIntegral.integral_add_adjacent_intervals (int 0 (π/2)) (int (π/2) π)
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [lower,t₁,t₂,fold,j₁,j₂,j₃]

end Littlewood.Diagrams
