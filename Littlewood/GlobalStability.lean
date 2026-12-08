module

public import Littlewood.ClassDistance

@[expose] public section

/-! Proposition 2.27, Theorem 4.5 and Corollary 4.6. The linked classes
supply the unstructured part of the symmetric difference and the largest
class supplies its distance to a single signed progression. -/
noncomputable section
open Finset Real MeasureTheory
open scoped symmDiff
namespace Littlewood

set_option maxHeartbeats 1600000 in
/-- The full structured stability estimate of Proposition 2.27. -/
theorem stableProgressionLower_proved : ∃ γ : ℝ,0<γ ∧ StableProgressionLower γ := by
  classical
  obtain ⟨η,hη,localB⟩ := stable_linked_window_proved
  let γ := min η (sharpConstant/2)
  have gp : 0<γ := lt_min hη (div_pos sharpConstant_pos (by norm_num))
  have gη : γ ≤ η := min_le_left .. 
  have gc : γ ≤ sharpConstant/2 := min_le_right ..
  let gain (Q : ProgressionSum) (t : ℝ) := η*max 0 (log ((signedDistance Q:ℝ)/t))
  refine ⟨γ,gp,?_⟩; intro m
  obtain ⟨D,hD,cert⟩ := progression_class_budget gain (fun k _ R _ => localB k R) m
  let K := (m:ℝ)+3
  have k₁ : 1 ≤ K := by dsimp only [K]; linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have addCost := mul_nonneg gp.le (log_nonneg k₁)
  refine ⟨D+γ*log K,?_⟩; intro A P f t hf hP ht he hfA
  have tp := zero_lt_one.trans_le ht
  by_cases small : (A.card:ℝ) ≤ t
  · have dl : (progressionDistance A:ℝ) ≤ t := (by exact_mod_cast progressionDistance_card A : (progressionDistance A:ℝ) ≤ A.card).trans small
    have a := log_nonpos (div_nonneg (Nat.cast_nonneg _) tp.le) ((div_le_one tp).mpr small)
    have b := log_nonpos (div_nonneg (Nat.cast_nonneg _) tp.le) ((div_le_one tp).mpr dl)
    rw [max_eq_left a,max_eq_left b,mul_zero,mul_zero]
    exact (by linarith only [hD,addCost] : 0+0-(D+γ*log K) ≤ 0).trans (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨I,w,hw,hcard,split,mass⟩ := cert A P f t hf hP ht he hfA (lt_of_not_ge small)
  let Q := subProgressions (fun i : Fin P.length => (P.get i))
  let n (i : Finset (Fin P.length)) := ((activeSupport (Q i)).card:ℝ)
  let R := ((signedDistance (Q w)):ℝ)
  let S := ∑ i ∈ I.erase w,max 0 (log (n i/t))
  have sn : 0 ≤ S := sum_nonneg fun _ _ => le_max_left ..
  have geo : (progressionDistance A:ℝ) ≤ (errorEnergy A P:ℝ)+R+∑ i ∈ I.erase w,n i := by
    dsimp only [R,n,Q]; exact_mod_cast distance_class_cover A P I Q hw split
  have logfit := distance_class_logs (I.erase w) n (Nat.cast_nonneg (progressionDistance A)) (s := R) (Nat.cast_nonneg _) tp
    (fun _ _ => Nat.cast_nonneg _) (geo.trans (add_le_add_left (add_le_add_left he _) _))
  have card : ((I.erase w).card:ℝ)+2 ≤ K := by
    have h : ((I.erase w).card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (card_le_card (erase_subset w I)).trans hcard
    dsimp only [K]; linarith only [h]
  have logC := log_le_log (by positivity) card
  change max 0 (log ((progressionDistance A:ℝ)/t)) ≤ log ((I.erase w).card+2)+max 0 (log (R/t))+S at logfit
  have goalR : max 0 (log ((progressionDistance A:ℝ)/t)) ≤ log K+max 0 (log (R/t))+S := by linarith only [logfit,logC]
  have one : η*max 0 (log (R/t)) ≤ ∑ i ∈ I,gain (Q i) t :=
    single_le_sum (f := fun i => gain (Q i) t) (fun i (_ : i ∈ I) => mul_nonneg hη.le (le_max_left ..)) hw
  have winner := (mul_le_mul_of_nonneg_right gη (le_max_left 0 (log (R/t)))).trans one
  have other := mul_le_mul_of_nonneg_right gc sn
  change sharpConstant*max 0 (log ((A.card:ℝ)/t))+(∑ i ∈ I,gain (Q i) t)+(sharpConstant/2)*S-D ≤ _ at mass
  linarith only [mass,winner,other,mul_le_mul_of_nonneg_left goalR gp.le]

/-- Theorem 4.5 with its sole external input. -/
theorem strongStability_of_primeGreenRuzsa (gr : PrimeGreenRuzsa) : StrongStability :=
  let ⟨_,hγ,stable⟩ := stableProgressionLower_proved
  strongStability_of_progressionStability gr hγ stable

/-- Corollary 4.6, including the uniform exponential bound on defects
and the upper bound on the length of the progression. -/
theorem near_minimizer_single_progression (gr : PrimeGreenRuzsa) :
    ∃ C : ℝ,0<C ∧ ∀ (A : Finset ℤ) (w : ℝ),A.Nonempty → 0 ≤ w →
      fourierL1 A ≤ fourierL1 (interval A.card)+w →
      ∃ p : AP,p.length ≤ A.card ∧ ((A ∆ p.points).card:ℝ) ≤ C*exp (C*w) :=
  single_progression_of_strongStability (strongStability_of_primeGreenRuzsa gr)

end Littlewood
