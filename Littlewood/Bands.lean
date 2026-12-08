module

public import Littlewood.Reconstruction
public import Littlewood.ScaleTails
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Logarithmic bands and the two scales in Lemma 3.3. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

private theorem density_on (A : Finset ℤ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (density A) (Icc a b) := (IntegrableOn.mono_set (μ := (volume : Measure ℝ))
    (t := Ioi 0) (s := Icc a b) (density_integrable A)) (fun _ hx => ha.trans_le hx.1)

private theorem pick_scale (A : Finset ℤ) {a b B : ℝ} (ha : 0 < a) (hab : a < b) (hB : 0 < B)
    (hint : (∫ s in Icc a b, density A s) ≤ 6*B*(log b-log a)) :
    ∃ s ∈ Icc a b, s*density A s ≤ 7*B := by
  by_contra! hn
  have h₁ : IntegrableOn (fun s : ℝ => 7*B*s⁻¹) (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne')) :
      ContinuousOn (fun s : ℝ => 7*B*s⁻¹) (Icc a b)).integrableOn_Icc
  have hle := setIntegral_mono_on h₁ (density_on A ha) measurableSet_Icc (fun s hs => by
    rw [← div_eq_mul_inv,div_le_iff₀ (ha.trans_le hs.1)]
    linarith [hn s hs])
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,
    integral_inv (by rw [uIcc_of_le hab.le]; intro hx; linarith [hx.1]),
    log_div (ha.trans hab).ne' ha.ne'] at hle
  nlinarith [mul_pos hB (sub_pos.mpr (log_lt_log ha hab))]

/-- Both cutoffs have bounded scale mass and bracket the central scale by at
least l². The integral over the full window is at most 6 B log l. -/
theorem reconstruction_bands (A : Finset ℤ) {B t l : ℝ} {ν : ℕ} (hl : 1 < l)
    (ht : 0 < t) (hB : 0 < B) (hν : l^3 ≤ ν) (h : LocalAverage A B t ν) :
    (∫ s in Icc (t/l^3) (t*l^3), density A s) ≤ 6*B*log l ∧
    ∃ slow ∈ Icc (t/l^3) (t/l^2), ∃ shigh ∈ Icc (t*l^2) (t*l^3),
      slow*density A slow ≤ 7*B ∧ shigh*density A shigh ≤ 7*B := by
  have hpos : 0 < l := by linarith
  have h₁ : 1 < l^3 := one_lt_pow₀ hl (by decide)
  have h₂ : l^2 < l^3 := pow_lt_pow_right₀ hl (by decide)
  have h₃ : t/l^3 < t/l^2 := div_lt_div_of_pos_left ht (by positivity) h₂
  have h₄ : t*l^2 < t*l^3 := mul_lt_mul_of_pos_left h₂ ht
  have h₅ : t/l^2 ≤ t := (div_le_self ht.le (one_le_pow₀ hl.le))
  have h₆ : t ≤ t*l^2 := le_mul_of_one_le_right ht.le (one_le_pow₀ hl.le)
  have hint := h (t/l^3) (t*l^3) (div_le_div_of_nonneg_left ht.le (by positivity) hν)
    (div_lt_self ht h₁) (lt_mul_of_one_lt_right ht h₁) (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hν ht.le)
  rw [log_mul ht.ne' (by positivity),log_div ht.ne' (by positivity),log_pow] at hint
  have full : (∫ s in Icc (t/l^3) (t*l^3), density A s) ≤ 6*B*log l := by linarith
  have sub {a b : ℝ} (ha : t/l^3 ≤ a) (hb : b ≤ t*l^3) :
      (∫ s in Icc a b, density A s) ≤ 6*B*log l := by
    exact (setIntegral_mono_set (density_on A (by positivity)) (Filter.Eventually.of_forall (density_nonneg A))
      (Filter.Eventually.of_forall (Icc_subset_Icc ha hb))).trans full
  have hlo := sub (a := t/l^3) le_rfl (h₅.trans (h₆.trans h₄.le))
  have hhi := sub (a := t*l^2) (h₃.le.trans (h₅.trans h₆)) (b := t*l^3) le_rfl
  obtain ⟨s,hs,hs'⟩ := pick_scale A (by positivity) h₃ hB (by
    convert hlo using 1
    rw [log_div ht.ne' (by positivity),log_div ht.ne' (by positivity),log_pow,log_pow]; ring)
  obtain ⟨r,hr,hr'⟩ := pick_scale A (by positivity) h₄ hB (by
    convert hhi using 1
    rw [log_mul ht.ne' (by positivity),log_mul ht.ne' (by positivity),log_pow,log_pow]; ring)
  exact ⟨full,s,hs,r,hr,hs',hr'⟩

end Littlewood
