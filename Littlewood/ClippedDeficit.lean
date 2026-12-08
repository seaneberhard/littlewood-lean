module

public import Littlewood.InverseTheorem
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Removing the first r units of amplitude gives a comparison function
for the induction on N/t in Proposition 4.3. -/
noncomputable section
open MeasureTheory Real
namespace Littlewood

def clippedMass (f : Torus → ℂ) (r : ℝ) := ∫ x,min ‖f x‖ r ∂torusHaar

def softRemainder (r : ℝ) (z : ℂ) := (1-min ‖z‖ r/‖z‖ : ℝ) • z

theorem softRemainder_norm {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖softRemainder r z‖ = ‖z‖-min ‖z‖ r := by
  by_cases hz : z=0
  · simp [hz,softRemainder,min_eq_left hr]
  have hp := norm_pos_iff.mpr hz
  have hs := (div_le_one hp).mpr (min_le_left ‖z‖ r)
  rw [softRemainder,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs),sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']

theorem softRemainder_dist {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖z-softRemainder r z‖=min ‖z‖ r := by
  by_cases hz : z=0
  · simp [hz,softRemainder,min_eq_left hr]
  have hp := norm_pos_iff.mpr hz
  have e : z-softRemainder r z=(min ‖z‖ r/‖z‖:ℝ) • z := by rw [softRemainder,sub_smul,one_smul,sub_sub_cancel]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_min hp.le hr) hp.le),div_mul_cancel₀ _ hp.ne']

private theorem clipped_integrable {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => min ‖f x‖ r) torusHaar := by
  apply (hf.integrable (by norm_num)).norm.mono' ((hf.aestronglyMeasurable.aemeasurable.norm.min aemeasurable_const).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (norm_nonneg _) hr)]; exact min_le_left ..)

theorem softRemainder_properties (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) {r : ℝ} (hr : 0 ≤ r) :
    let g (x : Torus) := softRemainder r (f x)
    MemLp g 2 torusHaar ∧
    (∫ x, ‖g x‖ ∂torusHaar)=(∫ x, ‖f x‖ ∂torusHaar)-clippedMass f r ∧
    (∫ x, ‖f x-g x‖^2 ∂torusHaar) ≤ r*clippedMass f r := by
  intro g
  have hm : AEStronglyMeasurable g torusHaar :=
    (aemeasurable_const.sub ((hf.aestronglyMeasurable.aemeasurable.norm.min aemeasurable_const).div hf.aestronglyMeasurable.aemeasurable.norm)).smul
      hf.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  have hg : MemLp g 2 torusHaar := hf.norm.mono' hm (Filter.Eventually.of_forall (fun x => by
    change ‖softRemainder r (f x)‖ ≤ ‖f x‖; rw [softRemainder_norm hr]; exact sub_le_self _ (le_min (norm_nonneg _) hr)))
  have ci := clipped_integrable hf hr
  refine ⟨hg,?_,?_⟩
  · simp only [g,softRemainder_norm hr,clippedMass,integral_sub (hf.integrable (by norm_num)).norm ci]
  · rw [clippedMass,← integral_const_mul]
    have de : Integrable (fun x => ‖f x-g x‖^2) torusHaar := (hf.sub hg).integrable_norm_pow (p := 2) (by decide)
    apply integral_mono de (ci.const_mul r)
    intro x; change ‖f x-softRemainder r (f x)‖^2 ≤ r*min ‖f x‖ r
    rw [softRemainder_dist hr,sq]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (le_min (norm_nonneg _) hr)

def LocalDeficitBound (A : Finset ℤ) (D t : ℝ) : Prop :=
  ∀ (g : Torus → ℂ) (u : ℝ), MemLp g 2 torusHaar → 2*t ≤ u →
    (∫ x,‖positiveSum A x-g x‖^2 ∂torusHaar) ≤ u →
    sharpConstant*log ((A.card:ℝ)/u)-D ≤ ∫ x,‖g x‖ ∂torusHaar

set_option maxHeartbeats 750000 in
/-- A bound on excess mass controls all truncated first moments. -/
theorem clippedMass_of_excess (A : Finset ℤ) (hA : A.Nonempty) (f : Torus → ℂ) (hf : MemLp f 2 torusHaar)
    {D t S : ℝ} (ht : 0<t) (he : (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t)
    (bad : (∫ x, ‖f x‖ ∂torusHaar) ≤ sharpConstant*log ((A.card:ℝ)/t)-D+S)
    (localB : LocalDeficitBound A D t) {r : ℝ} (hr : t ≤ r) :
    clippedMass f r ≤ 2*S+1+log (r/t) := by
  let L := clippedMass f r
  have hL : 0 ≤ L := integral_nonneg (fun x => le_min (norm_nonneg _) (ht.le.trans hr))
  let g (x : Torus) := softRemainder r (f x)
  let u := 2*t+2*r*L
  have hu : 2*t ≤ u := le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ 2*r) hL)
  have hup : 0 < u := (by linarith : 0<2*t).trans_le hu
  obtain ⟨hg,mass,en⟩ := softRemainder_properties f hf (ht.le.trans hr)
  have errG : (∫ x,‖positiveSum A x-g x‖^2 ∂torusHaar) ≤ u := by
    have iA : Integrable (fun x => ‖positiveSum A x-f x‖^2) torusHaar := ((cm_l2 _).sub hf).integrable_norm_pow (p := 2) (by decide)
    have iB : Integrable (fun x => ‖f x-g x‖^2) torusHaar := (hf.sub hg).integrable_norm_pow (p := 2) (by decide)
    have iG : Integrable (fun x => ‖positiveSum A x-g x‖^2) torusHaar := ((cm_l2 _).sub hg).integrable_norm_pow (p := 2) (by decide)
    have leftI := iA.const_mul (2 : ℝ)
    have rightI := iB.const_mul (2 : ℝ)
    have sumI := leftI.fun_add rightI
    have h := integral_mono iG sumI (fun x => by
      have tri := norm_add_le (positiveSum A x-f x) (f x-g x)
      rw [sub_add_sub_cancel] at tri
      change ‖positiveSum A x-g x‖^2 ≤ 2*‖positiveSum A x-f x‖^2+2*‖f x-g x‖^2
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2,sq_nonneg (‖positiveSum A x-f x‖-‖f x-g x‖)])
    rw [integral_add (f := fun x => 2*‖positiveSum A x-f x‖^2) (g := fun x => 2*‖f x-g x‖^2) leftI rightI,integral_const_mul,integral_const_mul] at h
    change _ ≤ r*L at en; dsimp only [u]; linarith only [h,he,en]
  have low := localB g u hg hu errG
  change (∫ x, ‖g x‖ ∂torusHaar)=(∫ x, ‖f x‖ ∂torusHaar)-L at mass
  have hn : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  rw [log_div hn.ne' ht.ne'] at bad
  rw [log_div hn.ne' hup.ne',mass] at low
  have hratio : u/t ≤ 2*(r/t)*(1+L) := by
    dsimp only [u]; rw [show 2*(r/t)*(1+L)=(2*r*(1+L))/t by ring]; apply div_le_div_of_nonneg_right _ ht.le; linarith
  have lgu := log_le_log (div_pos hup ht) hratio
  rw [log_div hup.ne' ht.ne',log_mul (mul_pos (by norm_num : (0:ℝ)<2) (div_pos (ht.trans_le hr) ht)).ne' (by positivity),log_mul (by norm_num : (2:ℝ) ≠ 0) (div_pos (ht.trans_le hr) ht).ne'] at lgu
  have small : sharpConstant ≤ 1/2 := by rw [sharpConstant,div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three]
  have h₁ : L-S ≤ sharpConstant*(log 2+log (r/t)+log (1+L)) := by
    linarith only [bad,low,mul_le_mul_of_nonneg_left lgu sharpConstant_pos.le]
  have nn : 0 ≤ log 2+log (r/t)+log (1+L) :=
    add_nonneg (add_nonneg (log_nonneg (by norm_num)) (log_nonneg ((one_le_div ht).mpr hr))) (log_nonneg (by linarith))
  have hh := h₁.trans (mul_le_mul_of_nonneg_right small nn)
  change L ≤ _
  linarith only [hh,log_two_lt_d9,log_le_sub_one_of_pos (by linarith : 0 < 1+L)]

/-- A putative counterexample of minimal scale ratio controls its whole
truncated first-moment profile by a logarithm. -/
theorem clippedMass_of_deficit (A : Finset ℤ) (hA : A.Nonempty) (f : Torus → ℂ) (hf : MemLp f 2 torusHaar)
    {D t : ℝ} (ht : 0<t) (he : (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t)
    (bad : (∫ x, ‖f x‖ ∂torusHaar) < sharpConstant*log ((A.card:ℝ)/t)-D)
    (localB : LocalDeficitBound A D t) {r : ℝ} (hr : t ≤ r) :
    clippedMass f r ≤ 1+log (r/t) := by
  simpa only [mul_zero,zero_add] using clippedMass_of_excess A hA f hf (S := 0) ht he (by simpa using bad.le) localB hr

end Littlewood
