module

public import Littlewood.StripMahler
public import Littlewood.EqualChordInterval

@[expose] public section

/-! Low scales on the width-one strip. A single extra row forces a ray
to touch the boundary. With two extra rows their extreme coefficients
give a stronger lower bound on the interior fibres. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood.Diagrams
namespace Strip

private theorem low_comparison (G : Diagram) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 1)
    (lower : ∀ t ∈ Ioc (0:ℝ) 1,f t ≤ log (G.regularizedMahler (t^2))) :
    (∫ t in Ioc (0:ℝ) 1,f t)-0.61 ≤ G.low := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have jc : Continuous EqualChord.intervalUpper := by unfold EqualChord.intervalUpper; fun_prop
  have ji : Integrable EqualChord.intervalUpper μ := (jc.intervalIntegrable ..).1
  have full : IntegrableOn G.layer (Ioi 0) := G.layer_energy.1.integral_prod_right
  have gi : Integrable G.layer μ := full.mono_set (fun _ ht => ht.1)
  have point (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : f t-EqualChord.intervalUpper t ≤ G.layer t := by
    have l := lower t ht
    rw [G.regularizedMahler_sq ht.1,log_mul (sq_pos_of_pos ht.1).ne' (exp_pos _).ne',log_pow,log_exp] at l
    rw [Diagram.layer,integral_sub (G.integrable_logLayer ht.1) (intervalLayer_formula ht.1).1]
    change _ ≤ G.logLayer t-intervalLayer t
    norm_num only [Nat.cast_ofNat] at l
    linarith only [l,EqualChord.interval_upper ht,intervalLayer_reciprocal ht.1]
  have cmp : (∫ t,f t-EqualChord.intervalUpper t ∂μ) ≤ G.low :=
    integral_mono_ae (fi.1.sub ji) gi ((ae_restrict_mem measurableSet_Ioc).mono point)
  rw [integral_sub (f := f) (g := EqualChord.intervalUpper) fi.1 ji] at cmp
  change (∫ t,f t ∂μ)-0.61 ≤ _
  have upper : (∫ t,EqualChord.intervalUpper t ∂μ) ≤ 0.61 := EqualChord.intervalUpper_integral
  linarith only [cmp,upper]

/-- Pairing t with 1−t gives a product equal to 4+(t−1/2)⁴. -/
private theorem boundary_integral :
    (0.685:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,log (1+(t+1/2)^2) := by
  let f (t : ℝ) := log (1+(t+1/2)^2)
  have fc : Continuous f := by dsimp [f]; fun_prop (disch := intros; positivity)
  have cmp (t : ℝ) : log 4 ≤ f t+f (1-t) := by
    dsimp only [f]; rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by norm_num)
    nlinarith only [show 0 ≤ (t-1/2)^4 by positivity]
  have rc : Continuous (fun t : ℝ => f (1-t)) := fc.comp (continuous_const.sub continuous_id)
  have l := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one (f := fun _ => log 4)
    intervalIntegrable_const ((fc.add rc).intervalIntegrable ..) (fun t _ => cmp t)
  have reflect : (∫ t in (0:ℝ)..1,f (1-t))=(∫ t in (0:ℝ)..1,f t) := by
    simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) f 1
  change (∫ t in (0:ℝ)..1,log 4) ≤ ∫ t in (0:ℝ)..1,f t+f (1-t) at l
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (fc.intervalIntegrable ..) (rc.intervalIntegrable ..),reflect] at l
  have l4 : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  rw [l4] at l; norm_num only [sub_zero,one_smul] at l
  change (0.685:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,f t
  rw [← intervalIntegral.integral_of_le zero_le_one]; linarith only [l,log_two_gt_d9]

private theorem multi_integral :
    (0.685:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,2*log (1+0.87*t) := by
  have k : (0.87:ℝ) ≠ 0 := by norm_num
  have l : (0.625:ℝ)<log 1.87 := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<1.87)).mpr
    exact (exp_bound' (n := 9) (by norm_num : (0:ℝ) ≤ 0.625) (by norm_num) (by decide)).trans_lt
      (by norm_num [Finset.sum_range_succ,Nat.factorial])
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun u => log (1+u)) k,
    intervalIntegral.integral_comp_add_left log 1,integral_log]
  norm_num only [mul_zero,mul_one,add_zero,log_one,one_mul,sub_zero,smul_eq_mul]
  linarith only [l]

end Strip

/-- The nonwide noninterval diagrams also have a uniform low-scale gain. -/
theorem Diagram.nonwide_low_bound (G : Diagram) (nw : ¬G.Wide) (ni : ¬G.IsInterval) :
    3/40 ≤ G.low := by
  obtain ⟨P⟩ := G.strip_presentation nw ni
  by_cases border : P.i=0 ∨ P.i=P.n ∨ P.j=0 ∨ P.j=P.n
  · have fc : Continuous (fun t : ℝ => log (1+(t+1/2)^2)) := by fun_prop (disch := intros; positivity)
    have cmp := Strip.low_comparison G (fc.intervalIntegrable ..)
      (fun t ht => log_le_log (by positivity) (Strip.boundary_mean P border ht.1))
    linarith only [cmp,Strip.boundary_integral]
  · have many := P.contact.resolve_left border
    push Not at border
    have lo {t : ℝ} (tp : 0<t) := Strip.multi_mean P (Nat.pos_of_ne_zero border.1) (Nat.pos_of_ne_zero border.2.2.1)
      (lt_of_le_of_ne P.left_le border.2.1) (lt_of_le_of_ne P.right_le border.2.2.2) many tp
    let f (t : ℝ) := 2*log (1+0.87*t)
    have hi : IntervalIntegrable f volume 0 1 := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
      apply continuousOn_const.mul; apply ContinuousOn.log (by fun_prop)
      intro t ht; have := ht.1; positivity
    have lower (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : f t ≤ log (G.regularizedMahler (t^2)) := by
      have tp := ht.1
      have sq := mul_le_mul_of_nonneg_left ht.2 tp.le
      have bound : (1+0.87*t)^2 ≤ 1+2*t+t^2/2 := by nlinarith only [sq,ht.1.le]
      have h := log_le_log (by positivity : 0<(1+0.87*t)^2) (bound.trans (lo ht.1))
      simpa only [f,log_pow,Nat.cast_ofNat] using h
    have cmp := Strip.low_comparison G hi lower
    change (∫ t in Ioc (0:ℝ) 1,f t)-0.61 ≤ G.low at cmp
    have integ : (0.685:ℝ) ≤ ∫ t in Ioc (0:ℝ) 1,f t := Strip.multi_integral
    linarith only [cmp,integ]

end Littlewood.Diagrams
