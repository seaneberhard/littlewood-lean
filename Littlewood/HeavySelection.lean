module

public import Littlewood.WinnerError

@[expose] public section

/-! Assemble the mixed fourth-moment estimate, the two prefix errors and
Proposition 2.8 to produce the heavy class. -/
noncomputable section
open MeasureTheory Finset Filter Real
namespace Littlewood

/-- The choice of l depends only on C,K. After fixing such an l the
budget holds at every sufficiently large t. -/
theorem eventually_heavy_budget {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ t : ℝ in atTop, ∀ α D L : ℝ, 0 ≤ α → D*l^2 ≤ C*t →
      α*l^2 ≤ C*t → L ≤ K*log l → 4*D+128*l*(1+α)*L < t := by
  let c := 1/(1+512*C*K)
  have hpos : 0 < 1+512*C*K := by positivity
  have he := Real.isLittleO_log_id_atTop.bound (show 0 < c by dsimp [c]; positivity)
  filter_upwards [he,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*C)] with l hl hl₁ hlC
  have hlog := log_nonneg hl₁
  have hl₀ : 0 ≤ l := by linarith
  change ‖log l‖ ≤ c*‖l‖ at hl
  rw [Real.norm_of_nonneg hlog,Real.norm_of_nonneg hl₀] at hl
  have hl₂ : 512*C*K*log l ≤ l := by
    dsimp [c] at hl
    rw [one_div,← div_eq_inv_mul] at hl
    nlinarith only [(le_div_iff₀ hpos).mp hl,hlog]
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (512*K*l*log l)] with t ht ht₂
  intro α D L hα hD he hL
  exact heavy_class_budget hl₁ hK ht hα hD he hL
    (by nlinarith only [hlC,mul_le_mul_of_nonneg_left hl₁ hl₀]) hl₂ ht₂

/-- The assigned sets are fibers of the maximizer. The integer targets on
the rest of the half-line are zero. -/
theorem heavy_class_of_mixed_moments {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (f : ι → Torus → ℂ) (w : ℤ → ℤ) (winner : ℤ → ι) (m : ℤ) {l t α D e L : ℝ}
    (hX : ∀ n ∈ X, n ≤ m) (hl : 1 ≤ l) (hα : 0 ≤ α)
    (hf : ∀ i ∈ I, MemLp (f i) 2 torusHaar)
    (hw : ∀ n ∈ X, winner n ∈ I ∧ ∀ i ∈ I, ‖fourierCoeff (f i) n‖ ≤ ‖fourierCoeff (f (winner n)) n‖)
    (hfit : ∀ i ∈ I, PrefixFit (f i) (fun n => if n ∈ X ∧ winner n = i then w n else 0) m α)
    (hsum : (∑ n ∈ X, ‖(w n:ℂ)-∑ i ∈ I, fourierCoeff (f i) n‖^2) ≤ D)
    (hcross : ∀ i ∈ I, ∀ j ∈ I.erase i,
      (∑ n ∈ X, (‖fourierCoeff (f i) n‖*‖fourierCoeff (f j) n‖)^2) ≤ e)
    (henergy : t ≤ ∑ n ∈ X, (w n:ℝ)^2)
    (hmass : (∑ i ∈ I, ∫ x, ‖f i x‖ ∂torusHaar) ≤ L)
    (hbudget : 4*(2*D+2*(I.card:ℝ)^3*sqrt (X.card*e))+128*l*(1+α)*L < t) :
    ∃ i ∈ I, (1/(64*π))*log l ≤ ∫ x, ‖f i x‖ ∂torusHaar := by
  classical
  let Y i := X.filter (fun n => winner n = i)
  let b (i : ι) (n : ℤ) := if n ∈ X ∧ winner n = i then w n else 0
  have hY (i : ι) : freqPrefix (Y i) m = Y i := filter_eq_self.mpr (fun _ hn => hX _ (mem_filter.mp hn).1)
  have hb {i : ι} {n : ℤ} (h : n ∈ Y i) : b i n = w n := if_pos (mem_filter.mp h)
  have hmap := fun n hn => (hw n hn).1
  apply heavy_class_of_prefix_estimates I f b Y m hα hl hf hfit _ _ hmass hbudget
  · simp_rw [hY]
    let err (n : ℤ) := ‖(w n:ℂ)-fourierCoeff (f (winner n)) n‖^2
    calc
      _ = ∑ i ∈ I, ∑ n ∈ Y i, err n := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro n hn
        rw [hb hn]; dsimp only [err]; rw [(mem_filter.mp hn).2,norm_sub_rev]
      _ = ∑ n ∈ X, err n := sum_fiberwise_of_maps_to hmap _
      _ ≤ _ := winner_error_bound I X (fun i n => fourierCoeff (f i) n) (fun n => (w n:ℂ)) winner hw hsum hcross
  · simp only [prefixEnergy,hY]
    rw [← sum_fiberwise_of_maps_to (s := X) (t := I) hmap (fun n => (w n:ℝ)^2)] at henergy
    apply henergy.trans_eq
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro n hn; rw [hb hn]

end Littlewood
