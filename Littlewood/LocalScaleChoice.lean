module

public import Littlewood.Maximal
public import Littlewood.Scale

@[expose] public section

/-! Good scale inside a fixed multiplicative interval, for a general
nonnegative density. The choice uses only the mass inside that interval. -/
noncomputable section
open Set Real MeasureTheory Metric
namespace Littlewood

theorem good_local_scale_with_excess (d : ℝ → ℝ) (hn : ∀ s,0 ≤ d s) {t v S : ℝ} (hS : 0 ≤ S) (ht : 0<t) (hv : 1 ≤ v)
    (hI : IntegrableOn d (Icc t (exp (1+S)*v^4*t)))
    (hmass : (∫ s in Icc t (exp (1+S)*v^4*t),d s) ≤ 14*(1+S+log ((exp (1+S)*v^4*t)/t))) :
    ∃ s : ℝ, v*t ≤ s ∧ v*s ≤ exp (1+S)*v^4*t ∧
      ∀ x y : ℝ,s/v ≤ x → x<s → s<y → y ≤ v*s →
        (∫ u in Icc x y,d u) ≤ 200*(log y-log x) := by
  let T := exp (1+S)*v^4*t
  let W := Icc t T
  let m := volume.restrict W
  let μ := (m.withDensity (fun s => ENNReal.ofReal (d s))).map log
  have hv₀ := zero_lt_one.trans_le hv
  have hT : 0 < T := by dsimp [T]; positivity
  have all : μ univ=ENNReal.ofReal (∫ s in W,d s) := by
    rw [show μ=(m.withDensity (fun s => ENNReal.ofReal (d s))).map log from rfl,Measure.map_apply measurable_log MeasurableSet.univ,
      preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hn)]
  letI : IsFiniteMeasure μ := ⟨by rw [all]; exact ENNReal.ofReal_lt_top⟩
  have tot : μ.real univ=∫ s in W,d s := by rw [Measure.real,all,ENNReal.toReal_ofReal (integral_nonneg hn)]
  have lT : log T=1+S+4*log v+log t := by dsimp [T]; rw [log_mul (by positivity) ht.ne',log_mul (exp_pos _).ne' (pow_pos hv₀ _).ne',log_exp,log_pow]; norm_num
  have lv := log_nonneg hv
  change (∫ s in W,d s) ≤ 14*(1+S+log (T/t)) at hmass
  rw [log_div hT.ne' ht.ne',lT] at hmass
  have thin : 4*μ.real univ < 200*((log T-log v)-(log v+log t)) := by rw [tot,lT]; linarith
  obtain ⟨r,hr,good⟩ := exists_goodAt μ (by norm_num : (0:ℝ)<200) (a := log v+log t) (b := log T-log v) (by rw [lT]; linarith) thin
  let s := exp r
  have hlo : v*t ≤ s := by rw [← log_le_iff_le_exp (mul_pos hv₀ ht),log_mul hv₀.ne' ht.ne']; exact hr.1
  have hhi : v*s ≤ T := by
    rw [← log_le_log_iff (mul_pos hv₀ (exp_pos r)) hT,log_mul hv₀.ne' (exp_pos r).ne']
    rw [log_exp]; linarith only [hr.2]
  refine ⟨s,hlo,hhi,?_⟩
  intro x y hx hxs hsy hy
  have htx : t ≤ x := ((le_div_iff₀ hv₀).mpr (by simpa [mul_comm] using hlo)).trans hx
  have hx₀ := ht.trans_le htx
  have hy₀ := hx₀.trans (hxs.trans hsy)
  have hsub : Icc x y ⊆ W := Icc_subset_Icc htx (hy.trans hhi)
  have pre : (log ⁻¹' Icc (log x) (log y)) ∩ W=Icc x y := by
    ext u; constructor
    · rintro ⟨⟨l,h⟩,hu⟩; have hp := ht.trans_le hu.1
      exact ⟨(log_le_log_iff hx₀ hp).mp l,(log_le_log_iff hp hy₀).mp h⟩
    · intro hu; exact ⟨⟨log_le_log hx₀ hu.1,log_le_log (hx₀.trans_le hu.1) hu.2⟩,hsub hu⟩
  have interval : μ.real (Icc (log x) (log y))=∫ u in Icc x y,d u := by
    rw [Measure.real,show μ=(m.withDensity (fun s => ENNReal.ofReal (d s))).map log from rfl,
      Measure.map_apply measurable_log measurableSet_Icc,withDensity_apply _ (measurable_log measurableSet_Icc)]
    simp only [m,Measure.restrict_restrict (measurable_log measurableSet_Icc),pre]
    rw [← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.mono_set (μ := volume) (s := Icc x y) (t := W) hI hsub) (Filter.Eventually.of_forall hn),
      ENNReal.toReal_ofReal (integral_nonneg hn)]
  let c := (log x+log y)/2
  let w := (log y-log x)/2
  have lo : c-w=log x := by dsimp only [c,w]; ring
  have hi : c+w=log y := by dsimp only [c,w]; ring
  have hb : r ∈ ball c w := by
    rw [Real.ball_eq_Ioo,lo,hi]
    exact ⟨(log_lt_iff_lt_exp hx₀).mpr hxs,(lt_log_iff_exp_lt hy₀).mpr hsy⟩
  have bound := good c w hb
  rw [Real.closedBall_eq_Icc,lo,hi,interval] at bound
  exact bound.trans_eq (by dsimp [w]; ring)

theorem good_local_scale (d : ℝ → ℝ) (hn : ∀ s,0 ≤ d s) {t v : ℝ} (ht : 0<t) (hv : 1 ≤ v)
    (hI : IntegrableOn d (Icc t (exp 1*v^4*t)))
    (hmass : (∫ s in Icc t (exp 1*v^4*t),d s) ≤ 14*(1+log ((exp 1*v^4*t)/t))) :
    ∃ s : ℝ, v*t ≤ s ∧ v*s ≤ exp 1*v^4*t ∧
      ∀ x y : ℝ,s/v ≤ x → x<s → s<y → y ≤ v*s →
        (∫ u in Icc x y,d u) ≤ 200*(log y-log x) := by
  simpa only [add_zero] using good_local_scale_with_excess d hn (S := 0) le_rfl ht hv (by simpa using hI) (by simpa using hmass)

end Littlewood
