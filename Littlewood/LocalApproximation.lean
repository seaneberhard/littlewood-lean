module

public import Littlewood.WindowError
public import Littlewood.WindowNorms
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Lemmas 3.3–3.5 together for the exact exponential sum. The function Y is
chosen before the shifts and the half-line. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

theorem local_approximation_exists (A : Finset ℤ) {B t l : ℝ} {ν : ℕ} (hl : 2 ≤ l)
    (ht : 0 < t) (hB : 0 < B) (hν : l^3 ≤ ν) (hloc : LocalAverage A B t ν) :
    ∃ (c r : ℝ) (u : C(Torus,ℂ)), c ∈ Icc (t/l^3) (t/l^2) ∧ r ∈ Icc (t*l^2) (t*l^3) ∧
      c*density A c ≤ 7*B ∧ r*density A r ≤ 7*B ∧ (∀ n : ℤ, n < 0 → fourierCoeff u n = 0) ∧
      let Y := truncatedSum A u c
      MemLp Y 2 torusHaar ∧ Function.support Y = levelSet A c ∧
      torusHaar.real (Function.support Y) ≤ 14*B*l^3/t ∧
      (∀ x ∈ Function.support Y, (1/2:ℝ)*(t/l^3) ≤ ‖Y x‖ ∧ ‖Y x‖ ≤ t*l^3) ∧
      (∫ x, ‖Y x‖ ∂torusHaar) ≤ 40*B*log l ∧
      (∫ x, ‖Y x‖^2 ∂torusHaar) ≤ 40*B*l^3*log l*t ∧
      ∀ (H : List ℤ) (m : ℤ), prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m ≤ 2*t →
        halfLineError Y A H m ≤ (28*(2^H.length:ℝ)^2+72)*B*t/l^2 := by
  have hl' : 1 < l := by linarith
  have hl₀ : 0 < l := by linarith
  obtain ⟨hint,c,hc,r,hr,hcM,hrM⟩ := reconstruction_bands A hl' ht hB hν hloc
  have hc₀ : 0 < c := (div_pos ht (pow_pos hl₀ 3)).trans_le hc.1
  have hcr : c ≤ r := hc.2.trans ((div_le_self ht.le (one_le_pow₀ hl'.le)).trans
    ((le_mul_of_one_le_right ht.le (one_le_pow₀ hl'.le)).trans hr.1))
  obtain ⟨u,hspec,hu,hdist,hamp⟩ := cutoff_factor A (hc₀.trans_le hcr) hB hrM
  let Y := truncatedSum A u c
  let E := levelSet A c
  have hp (x : Torus) (hx : x ∈ E) : (1/2:ℝ)*c ≤ ‖Y x‖ ∧ ‖Y x‖ ≤ r := by
    have hca : c ≤ ‖positiveSum A x‖ := hx
    have hh := hamp x
    change _ ≤ ‖(levelSet A c).indicator _ x‖ ∧ ‖(levelSet A c).indicator _ x‖ ≤ _
    rw [indicator_of_mem hx]
    exact ⟨(mul_le_mul_of_nonneg_left (le_min hca hcr) (by norm_num)).trans hh.1,hh.2.trans (min_le_right ..)⟩
  have hsupp : Function.support Y = E := by
    ext x; constructor
    · contrapose!; intro hx; simp [Y,truncatedSum,show x ∉ levelSet A c from hx]
    · intro hx; exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < (1/2:ℝ)*c) (hp x hx).1)
  have hlog₂ : (1/2:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (1/2:ℝ) ≤ log l := hlog₂.le.trans (log_le_log (by norm_num) hl)
  have hsupport := (le_div_iff₀ (mul_pos hc₀ (by linarith : 0 < log 2))).mp (levelSet_bound A hc₀)
  have hsupport' : torusHaar.real E*c ≤ 14*B := by
    change torusHaar.real E * (c*log 2) ≤ _ at hsupport
    nlinarith only [hsupport,hcM,mul_le_mul_of_nonneg_left hlog₂.le (mul_nonneg (measureReal_nonneg) hc₀.le : 0 ≤ torusHaar.real E*c)]
  have hsize : torusHaar.real E ≤ 14*B*l^3/t := by
    apply (le_div_iff₀ ht).mpr
    have htc := (div_le_iff₀ (pow_pos hl₀ 3)).mp hc.1
    nlinarith only [mul_le_mul_of_nonneg_left htc (measureReal_nonneg : 0 ≤ torusHaar.real E),
      mul_le_mul_of_nonneg_right hsupport' (pow_nonneg hl₀.le 3)]
  have hsub : Icc c r ⊆ Icc (t/l^3) (t*l^3) := Icc_subset_Icc hc.1 hr.2
  have hi := IntegrableOn.mono_set (t := Ioi (0:ℝ)) (s := Icc (t/l^3) (t*l^3)) (μ := (volume : Measure ℝ)) (density_integrable A) (fun _ hx => (div_pos ht (pow_pos hl₀ 3)).trans_le hx.1)
  have hband := (setIntegral_mono_set hi (Filter.Eventually.of_forall (density_nonneg A))
    (Filter.Eventually.of_forall hsub)).trans hint
  obtain ⟨hL,h₂⟩ := truncated_norms A u hc₀ hcr (fun x => (hamp x).2)
  have hL' : (∫ x, ‖Y x‖ ∂torusHaar) ≤ 40*B*log l := by
    change log 2 * (∫ x, ‖Y x‖ ∂torusHaar) ≤ _ at hL
    have hL₀ : (1/2:ℝ)*(∫ x, ‖Y x‖ ∂torusHaar) ≤ 7*B+6*B*log l :=
      (mul_le_mul_of_nonneg_right hlog₂.le (integral_nonneg fun x => norm_nonneg (Y x))).trans
        (hL.trans (add_le_add hcM hband))
    linarith only [hL₀,mul_le_mul_of_nonneg_left hlog hB.le]
  refine ⟨c,r,u,hc,hr,hcM,hrM,hspec,truncatedSum_memLp A u c,hsupp,hsupp ▸ hsize,?_,hL',?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := hp x (hsupp ▸ hx)
    exact ⟨(mul_le_mul_of_nonneg_left hc.1 (by norm_num)).trans h₁,h₂.trans hr.2⟩
  · exact h₂.trans ((mul_le_mul hr.2 hL' (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans_eq (by ring))
  · intro H m hm; exact halfLineError_bound A H m u hspec hu hB hc₀ ht hl₀ hc.2 hr.1 hcM hdist hm

end Littlewood
