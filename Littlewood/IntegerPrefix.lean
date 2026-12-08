module

public import Littlewood.HeavyClass

@[expose] public section

/-! Half-line formulations with infinite sums. Square-summability of the
integer approximant on the half-line forces its support there to be finite. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

def cutoffError (f : Torus → ℂ) (b : ℤ → ℤ) (m n : ℤ) : ℝ :=
  if n ≤ m then ‖fourierCoeff f n-(b n:ℂ)‖^2 else 0

def cutoffEnergy (b : ℤ → ℤ) (m : ℤ) : ℝ := ∑' n : ℤ, if n ≤ m then (b n:ℝ)^2 else 0

theorem prefixFit_iff_summable {f : Torus → ℂ} {b : ℤ → ℤ} {m : ℤ} {α : ℝ} :
    PrefixFit f b m α ↔ Summable (cutoffError f b m) ∧ (∑' n, cutoffError f b m n) ≤ α := by
  classical
  have hz (n) : 0 ≤ cutoffError f b m n := by unfold cutoffError; split <;> positivity
  constructor
  · intro h
    have H (X : Finset ℤ) : ∑ n ∈ X, cutoffError f b m n ≤ α := by
      simp only [cutoffError,← Finset.sum_filter]
      exact h _ fun i hi => (Finset.mem_filter.mp hi).2
    have hs := summable_of_sum_le hz H
    exact ⟨hs,hs.tsum_le_of_sum_le H⟩
  · rintro ⟨hs,h⟩ X hX
    apply (le_trans _ h)
    convert hs.sum_le_tsum X (fun n _ => hz n) using 1
    exact Finset.sum_congr rfl fun n hn => by simp [cutoffError,hX n hn]

theorem integer_prefix_finite {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) {b : ℤ → ℤ} {m : ℤ}
    {α : ℝ} (hfit : PrefixFit f b m α) : {n : ℤ | n ≤ m ∧ b n ≠ 0}.Finite := by
  classical
  by_contra hinf
  let C := 2*((∫ x, ‖f x‖^2 ∂torusHaar)+α)
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨X,hX,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
  have H (n) (hn : n ∈ X) : (1:ℝ) ≤ 2*(‖fourierCoeff f n‖^2+‖fourierCoeff f n-(b n:ℂ)‖^2) := by
    have h₁ := one_le_norm_int (hX hn).2
    have h₂ := norm_sub_le (fourierCoeff f n) (fourierCoeff f n-(b n:ℂ))
    rw [sub_sub_cancel] at h₂
    have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (h₁.trans h₂) 2
    nlinarith only [h₃,sq_nonneg (‖fourierCoeff f n‖-‖fourierCoeff f n-(b n:ℂ)‖)]
  have hall := Finset.sum_le_sum H
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hall
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one,hcard] at hall
  have h₁ := bessel_finite X hf
  have h₂ := hfit X (fun n hn => (hX hn).1)
  dsimp [C] at hk; linarith

theorem full_prefix_witness {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) {b : ℤ → ℤ} {m : ℤ}
    {α : ℝ} (hfit : PrefixFit f b m α) : ∃ T : Finset ℤ, cutoffEnergy b m = prefixEnergy T b m := by
  classical
  let T := (integer_prefix_finite hf hfit).toFinset
  refine ⟨T,?_⟩
  rw [cutoffEnergy,tsum_eq_sum (s := T)]
  · simp [prefixEnergy,freqPrefix,Finset.sum_filter]
  · intro n hn; by_cases h : n ≤ m
    · have hz : b n = 0 := by by_contra he; exact hn (((integer_prefix_finite hf hfit).mem_toFinset).mpr ⟨h,he⟩)
      simp [hz]
    · simp [h]

/-- Proposition 2.8 with the full squared energy of the half-line. -/
theorem localized_littlewood {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) {b : ℤ → ℤ} {m : ℤ} {α : ℝ}
    (hsum : Summable (cutoffError f b m)) (herr : (∑' n, cutoffError f b m n) ≤ α) :
    (∀ s : ℝ, 64*(1+α) ≤ s → s ≤ cutoffEnergy b m → 1/64 ≤ scaleMass torusHaar f s) ∧
    (64*(1+α) ≤ cutoffEnergy b m →
      (1/(64*Real.pi))*Real.log (cutoffEnergy b m/(64*(1+α))) ≤ ∫ x, ‖f x‖ ∂torusHaar) := by
  have h := prefixFit_iff_summable.mpr ⟨hsum,herr⟩
  obtain ⟨T,he⟩ := full_prefix_witness hf h
  rw [he]
  exact ⟨fun _ => local_scale_floor hf b m T h,local_littlewood_lower hf b m T h⟩

end Littlewood
