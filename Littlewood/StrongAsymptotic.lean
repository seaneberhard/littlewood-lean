module

public import Littlewood.IntervalScaleLower
public import Littlewood.ScaleIntegration

@[expose] public section

/-! The sharp asymptotic strong Littlewood conjecture, assuming the
published prime-cyclic Green–Ruzsa structural theorem. -/
noncomputable section
open Finset Real MeasureTheory
namespace Littlewood

theorem progressionSpectrum_even_norm (P : ProgressionSum) (x : Torus) :
    ‖progressionSpectrum P (-x)‖=‖progressionSpectrum P x‖ := by
  have e (n : ℤ) : fourier n (-x)=(starRingEnd ℂ) (fourier n x) := by
    rw [← fourier_neg]; simp [fourier_apply]
  simp only [progressionSpectrum,trigPoly_apply,e]
  rw [← Complex.norm_conj (∑ n ∈ domain ∅ P,(value P n:ℂ)*fourier n x)]
  simp only [map_sum,map_mul,map_intCast]

private theorem interval_scale_density (P : ProgressionSum) (hs : ∀ u ∈ P,u.progression.step=1)
    (k : ℕ) (hk : P.length ≤ k) {y : ℝ} (hy : 0 < y) (hsize : (2*k:ℝ)/y < (activeSupport P).card) :
    (4/π)/y ≤ (2*π/log 2)*(∫ s in (1:ℝ)..2, ‖progressionSpectrum P ((s*y:ℝ):Torus)‖)+
      intervalScaleCost k*(clusterError (clusterScales (univ.image (intervalEnd P))) y/y) := by
  let A (s : ℝ) := ‖waveSum univ (fun i => (intervalJump P i:ℂ)) (fun i => (intervalEnd P i:ℝ)*y) s‖
  let B (s : ℝ) := ‖progressionSpectrum P ((s*y:ℝ):Torus)‖
  have hA : Continuous A := (waveSum_continuous ..).norm
  have hB : Continuous B := (progressionSpectrum P).continuous.norm.comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.mul continuous_const))
  have point (s : ℝ) (hs' : s ∈ Set.Icc 1 2) : A s/s ≤ (2*π*y)*B s := by
    have hp := zero_lt_one.trans_le hs'.1
    have eq : A s = ‖waveSum univ (fun i => (intervalJump P i:ℂ)) (fun i => (intervalEnd P i:ℝ)) (s*y)‖ := by
      dsimp only [A,waveSum]; congr 1; apply sum_congr rfl; intro i _; congr 2; ring
    rw [eq,intervalJump_spectrum P hs,norm_mul]
    have chord := wave_chord_le 0 (s*y)
    rw [wave_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hp.le hy.le)] at chord
    apply (div_le_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_right chord (norm_nonneg _)).trans_eq (by dsimp only [B]; ring)
  have den (s : ℝ) (hs' : s ∈ Set.uIcc 1 2) : s ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num)] at hs'; exact (zero_lt_one.trans_le hs'.1).ne'
  have bound := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ) ≤ 2)
    ((hA.continuousOn.div continuousOn_id den).intervalIntegrable)
    ((continuous_const.mul hB).intervalIntegrable ..) point
  change (∫ s in (1:ℝ)..2,A s/s) ≤ ∫ s in (1:ℝ)..2,(2*π*y)*B s at bound
  rw [← dyadicIntegral_eq,intervalIntegral.integral_const_mul] at bound
  let E := clusterError (clusterScales (univ.image (intervalEnd P))) y
  have low := interval_scale_lower P hs k hk hy hsize
  change 4/π ≤ dyadicIntegral A/log 2+intervalScaleCost k*E at low
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  apply (div_le_iff₀ hy).mpr
  change _ ≤ ((2*π/log 2)*(∫ s in (1:ℝ)..2,B s)+intervalScaleCost k*(E/y))*y
  rw [add_mul,show intervalScaleCost k*(E/y)*y=intervalScaleCost k*E by field_simp]
  apply low.trans; apply add_le_add_left
  exact (div_le_div_of_nonneg_right bound hlog.le).trans_eq (by ring)

theorem intervalWindowLower_proved : IntervalWindowLower := by
  classical
  intro k
  let J : ℝ := 4*(2*k+1)
  let D : ℝ := (2*k)^2+1
  let K := intervalScaleCost k
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hpJ := zero_lt_one.trans_le hJ
  have hK := (intervalScaleCost_pos k).le
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ K*(4*D)/π := by exact div_nonneg (mul_nonneg hK (by positivity)) pi_pos.le
  refine ⟨sharpConstant*log J+K*(4*D)/π,?_⟩
  intro P t hk ht hs
  let n : ℝ := (activeSupport P).card
  let H := univ.image (intervalEnd P)
  let F (x : ℝ) := ‖progressionSpectrum P (x:Torus)‖
  have hFc : Continuous F := (progressionSpectrum P).continuous.norm.comp (AddCircle.continuous_mk' _)
  have ht₀ := zero_lt_one.trans_le ht
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  change sharpConstant*max 0 (log (n/t))-_ ≤ _
  by_cases small : n/t ≤ J
  · have l : max 0 (log (n/t)) ≤ log J := by
      apply max_le (log_nonneg hJ)
      by_cases zero : n=0
      · simp only [zero,zero_div,log_zero]; exact log_nonneg hJ
      exact log_le_log (div_pos (lt_of_le_of_ne hn₀ (Ne.symm zero)) ht₀) small
    exact (by linarith only [mul_le_mul_of_nonneg_left l sharpConstant_pos.le,hC] : _ ≤ (0:ℝ)).trans
      (integral_nonneg fun _ => norm_nonneg _)
  have large := lt_of_not_ge small
  have hnt := hpJ.trans large
  have hn := (div_pos_iff_of_pos_right ht₀).mp hnt
  let a : ℝ := (2*k+1)/n
  let b : ℝ := 1/(4*t)
  have ha : 0<a := by dsimp only [a]; positivity
  have hb : 0<b := by dsimp only [b]; positivity
  have ratio : b/a=(n/t)/J := by dsimp [a,b,J]; field_simp [hn.ne',ht₀.ne',show (2*(k:ℝ)+1) ≠ 0 by positivity]; ring
  have hab : a ≤ b := (one_le_div ha).mp (by rw [ratio]; exact (one_le_div hpJ).mpr large.le)
  have scale : ∀ y ∈ Set.Ioc a b, (4/π)/y ≤ (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y) := by
    intro y hy; have hy₀ := ha.trans hy.1
    apply interval_scale_density P hs k hk hy₀
    apply (div_lt_iff₀ hy₀).mpr
    have low := (div_lt_iff₀ hn).mp hy.1
    change 2*(k:ℝ) < n*y; linarith only [low,mul_comm y n]
  have lower := integrate_interval_scales F hFc (fun _ => norm_nonneg _) H ha hab hK scale
  have cap : (H.card:ℝ) ≤ 2*(k:ℝ) := by
    have h : H.card ≤ Fintype.card (EndIndex P) := card_image_le.trans_eq card_univ
    have h' : Fintype.card (EndIndex P)=P.length*2 := by simp [EndIndex,Fintype.card_prod]
    rw [h'] at h; exact_mod_cast (h.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hk))
  have count : ((clusterScales H).card:ℝ) ≤ D := by
    have h : ((clusterScales H).card:ℝ) ≤ (H.card:ℝ)^2+1 := by exact_mod_cast clusterScales_card H
    exact h.trans (add_le_add_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) _)
  have radius : 2*b=1/(2*t) := by dsimp [b]; ring
  have half : 2*b ≤ 1/2 := by rw [radius]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have arc := even_window_arc (fun x => ‖progressionSpectrum P x‖) (progressionSpectrum P).continuous.norm
    (fun _ => norm_nonneg _) (progressionSpectrum_even_norm P) 1 (by linarith : 0 ≤ 2*b) half (by simpa using radius.le)
  rw [ratio,log_div hnt.ne' hpJ.ne'] at lower
  rw [max_eq_right (log_nonneg (hJ.trans large.le))]
  have hl := mul_le_mul_of_nonneg_left arc pi_pos.le
  change π*(2*∫ x in (0:ℝ)..2*b,F x) ≤ _ at hl
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 4)) hK
  have sh : π*sharpConstant=4/π := by unfold sharpConstant; field_simp; ring
  apply le_of_mul_le_mul_left (a := π) _ pi_pos
  rw [mul_sub,mul_add,← mul_assoc,← mul_assoc,sh,show π*(K*(4*D)/π)=K*(4*D) by field_simp]
  rw [mul_sub,show 2*π*(∫ x in (0:ℝ)..2*b,F x)=π*(2*(∫ x in (0:ℝ)..2*b,F x)) by ring] at lower
  have tot := lower.trans (add_le_add hl he)
  exact (by ring : 4/π*log (n/t)-(4/π*log J+K*(4*D))=(4/π*log (n/t)-4/π*log J)-K*(4*D)).le.trans (sub_le_iff_le_add.mpr tot)

/-- Conjecture 1.1 with only Green–Ruzsa as an external input. -/
theorem strongAsymptotic_of_primeGreenRuzsa (gr : PrimeGreenRuzsa) : StrongAsymptotic :=
  strongLittlewood_of_intervals gr intervalWindowLower_proved

end Littlewood
