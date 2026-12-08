module

public import Littlewood.BlockSampling
public import Littlewood.MixedDifferences

@[expose] public section

/-! The deterministic one-direction inverse theorem for arbitrary integer
coefficients, followed by its one-random-shift consequence. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

theorem coeffEnergy_neg_shift (a : Coefficients) (s : ℤ) :
    coeffEnergy (coeffDiff (-s) a) = coeffEnergy (coeffDiff s a) := by
  let v := coeffVector a
  have e : frequencyTranslate s (v-frequencyTranslate (-s) v) = -(v-frequencyTranslate s v) := by
    ext j; change v (j-s)-v (j-s-(-s)) = -(v j-v (j-s)); simp
  have h := norm_frequencyTranslate s (v-frequencyTranslate (-s) v)
  rw [e,norm_neg] at h
  simpa only [← coeffVector_energy,coeffVector_diff,v] using congrArg (·^2) h.symm

theorem coeffVariation_le_energy (a : Coefficients) : (coeffVariation a:ℝ) ≤ coeffEnergy a := by
  unfold coeffVariation coeffEnergy; push_cast
  apply sum_le_sum; intro x _
  have h : ((a x).natAbs:ℤ) ≤ (a x)^2 := by
    rw [Int.natCast_natAbs]
    by_cases h : 0 ≤ a x
    · rw [abs_of_nonneg h]; rcases h.eq_or_lt with he|hp
      · rw [← he]; norm_num
      · nlinarith only [mul_nonneg h (show 0 ≤ a x-1 by omega)]
    · rw [abs_of_neg (lt_of_not_ge h)]; nlinarith only [mul_nonneg (show 0 ≤ -(a x) by omega) (show 0 ≤ -(a x)-1 by omega)]
  simpa only [Int.cast_natCast,Int.cast_pow] using (Int.cast_le (R := ℝ)).mpr h

/-- A single q-lattice block sample has error at most 4D and is a signed
sum of at most 4D/H progressions, each of step q. -/
theorem one_direction_sampling (a : Coefficients) {q H : ℕ} (hq : 0 < q) (hH : 0 < H) {D : ℝ} (hD : 0 ≤ D)
    (hper : ∀ z : ℤ, 0 ≤ z → z ≤ H → coeffEnergy (coeffDiff (z*q) a) ≤ D) :
    ∃ P : ProgressionSum, (P.length:ℝ)*H ≤ 4*D ∧ (∀ p ∈ P, p.progression.step = q) ∧ coeffApprox a P (4*D) := by
  classical
  let U := Ico (0:ℤ) H
  let b := blockSample a q H hH
  let e (u : ℤ) := coeffEnergy (a-b u)
  let j (u : ℤ) := coeffEnergy (coeffDiff q (b u))
  have epos (v : Coefficients) : 0 ≤ coeffEnergy v := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ := blockSample_total_error a (q := q) hH
  have h₂ := (blockSample_total_jumps a hq hH).trans (hper H (Int.natCast_nonneg _) le_rfl)
  have hp (z : ℤ) (hz : z ∈ Icc (-(H:ℤ)) H) : coeffEnergy (coeffDiff (z*q) a) ≤ D := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hz
    by_cases h : 0 ≤ z
    · exact hper z h hu
    · rw [← coeffEnergy_neg_shift,← neg_mul]; exact hper (-z) (by omega) (by omega)
  have hcount : (Icc (-(H:ℤ)) H).card = 2*H+1 := by rw [Int.card_Icc]; omega
  have hU : U.card = H := by simp [U]
  have h₃ := sum_le_sum hp
  simp only [sum_const,nsmul_eq_mul,hcount,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h₃
  obtain ⟨u,_,hmin⟩ := U.exists_min_image (fun u => e u+H*j u) (card_pos.mp (hU ▸ hH))
  have hm := sum_le_sum hmin
  simp only [sum_const,nsmul_eq_mul,hU,sum_add_distrib,← mul_sum] at hm
  change (∑ u ∈ U, e u) ≤ _ at h₁
  change (∑ u ∈ U, j u) ≤ D at h₂
  have hHR : 0 < (H:ℝ) := by exact_mod_cast hH
  have hscore : e u + H*j u ≤ 4*D := by
    apply le_of_mul_le_mul_left _ hHR
    have hhd : D ≤ H*D := le_mul_of_one_le_left hD (by exact_mod_cast (show 1 ≤ H by omega))
    linarith only [hm,h₁,h₃,mul_le_mul_of_nonneg_left h₂ hHR.le,hhd]
  obtain ⟨P,hP,hstep,hval⟩ := integer_run_representation (b u) q hq
  refine ⟨P,?_,hstep,?_⟩
  · rw [hP]
    have h := mul_le_mul_of_nonneg_right (coeffVariation_le_energy (coeffDiff q (b u))) hHR.le
    change _ ≤ j u * H at h; linarith only [h,hscore,epos (a-b u)]
  · intro X
    have hh := coeffEnergy_partial (a-b u) X
    simp only [Finsupp.sub_apply,Int.cast_sub] at hh
    simp_rw [hval]; exact hh.trans (by change e u ≤ _; linarith only [hscore,mul_nonneg hHR.le (epos (coeffDiff q (b u)))])

theorem deterministic_single_direction {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (a : Coefficients) (q : ℕ), 0 < q →
    (∀ z : ℤ, 0 ≤ z → (z:ℝ) ≤ c*t → coeffEnergy (coeffDiff (z*q) a) ≤ Λ*t) →
    ∃ P : ProgressionSum, P.length ≤ C ∧ (∀ p ∈ P, p.progression.step = q) ∧ coeffApprox a P (C*t) := by
  let C := ⌈max (8*Λ/c) (4*Λ)⌉₊
  have hC : 8*Λ/c ≤ C := (le_max_left ..).trans (Nat.le_ceil _)
  have hC' : 4*Λ ≤ C := (le_max_right ..).trans (Nat.le_ceil _)
  refine ⟨C,2/c,?_⟩
  intro t h₀ ht a q hq hper
  let H := ⌊c*t⌋₊
  have h₁ : (H:ℝ) ≤ c*t := Nat.floor_le (by positivity)
  have h₂ : c*t < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hct := (div_le_iff₀ hc).mp h₀
  have hH : 0 < H := by
    by_contra! hn; have h : H = 0 := by omega
    rw [h,Nat.cast_zero] at h₂; linarith
  obtain ⟨P,hN,hstep,hE⟩ := one_direction_sampling a hq hH (mul_nonneg hΛ.le ht.le)
    (fun z hz hh => hper z hz ((show (z:ℝ) ≤ H by exact_mod_cast hh).trans h₁))
  refine ⟨P,?_,hstep,fun X => (hE X).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC' ht.le)⟩
  have hhalf : c*t ≤ (2:ℝ)*H := by linarith
  have hn : (P.length:ℝ) ≤ 8*Λ/c := (le_div_iff₀ hc).mpr (by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hN,mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg P.length)])
  exact_mod_cast hn.trans hC

end Littlewood
