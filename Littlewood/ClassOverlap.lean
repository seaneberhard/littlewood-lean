module

public import Littlewood.ProgressionOverlap

@[expose] public section

/-! The cross-class estimate in the proof of Proposition 2.27. A cap
on the sum survives cancellations among arbitrarily long terms in a class. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

private theorem min_sum_bound {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {x : ℝ} (hx : 0 ≤ x) : min x (∑ i ∈ S, a i) ≤ ∑ i ∈ S, min x (a i) := by
  classical
  by_cases high : ∃ i ∈ S, x ≤ a i
  · obtain ⟨i,hi,h⟩ := high
    apply (min_le_left ..).trans
    exact (min_eq_left h).symm.le.trans (single_le_sum (f := fun j => min x (a j)) (fun j _ => le_min hx (ha j)) hi)
  · push_neg at high
    exact (min_le_right ..).trans_eq (sum_congr rfl fun i hi => (min_eq_right (high i hi).le).symm)

private theorem capped_pair {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {v m : ℝ} (hm : 0 ≤ m) (hc : v ≤ m)
    (h₁ : v ≤ ∑ i ∈ I, a i) (h₂ : v ≤ ∑ j ∈ J, b j) :
    v ≤ ∑ i ∈ I, ∑ j ∈ J, min m (min (a i) (b j)) := by
  let z := min m (∑ j ∈ J, b j)
  have hz : 0 ≤ z := le_min hm (sum_nonneg fun j _ => hb j)
  apply (le_min (le_min hc h₂) h₁).trans ((min_sum_bound I a ha hz).trans ?_)
  apply sum_le_sum
  intro i _
  have eq : min z (a i) = min (min m (a i)) (∑ j ∈ J, b j) := by dsimp [z]; ac_rfl
  rw [eq]
  exact (min_sum_bound J b hb (le_min hm (ha i))).trans_eq (sum_congr rfl (fun j _ => min_assoc ..))

/-- If every step in the first class is separated from every step in
the second, their common Fourier mass costs one logarithm divided by Λ
per pair of terms. The cap m bounds either component and can be chosen
after cancellations. -/
theorem cross_class_window {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → AP) (b : κ → AP)
    (V : Set Torus) (F G : Torus → ℂ)
    (hF : ∀ x, ‖F x‖ ≤ ∑ i ∈ I, ‖positiveSum (a i).points x‖)
    (hG : ∀ x, ‖G x‖ ≤ ∑ j ∈ J, ‖positiveSum (b j).points x‖)
    {m t Λ : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hΛ : 0 < Λ)
    (hc : ∀ x, min ‖F x‖ ‖G x‖ ≤ m)
    (hsep : ∀ i ∈ I, ∀ j ∈ J, Λ*(Nat.gcd (a i).step (b j).step:ℝ) ≤ (max (a i).step (b j).step:ℕ)) :
    (∫ x in V, min ‖F x‖ ‖G x‖ ∂torusHaar) ≤ (I.card:ℝ)*J.card*
      (t*torusHaar.real V+1/t+max 0 (log (m/t))/Λ) := by
  classical
  let W (i : ι) (j : κ) (x : Torus) := min m (min ‖positiveSum (a i).points x‖ ‖positiveSum (b j).points x‖)
  have continuousW (i j) : Continuous (W i j) := continuous_const.min ((positiveSum _).continuous.norm.min (positiveSum _).continuous.norm)
  have hW (i j) : IntegrableOn (W i j) V torusHaar :=
    ((continuousW i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have small_bound (p q : AP) (x : Torus) :
      min m (min ‖positiveSum p.points x‖ ‖positiveSum q.points x‖) ≤ cappedTwoFrequency p.step q.step m x := by
    let u := max ‖p.step • x‖ ‖q.step • x‖
    change _ ≤ (if u = 0 then m else min m (1/(2*u)))
    by_cases h : u = 0
    · rw [if_pos h]; exact min_le_left .. 
    · rw [if_neg h]
      have h' := progression_minimum_le p q x
      change _ ≤ (if u = 0 then _ else min _ (1/(2*u))) at h'
      rw [if_neg h] at h'
      exact min_le_min_left _ (h'.trans (min_le_right ..))
  have bound (i j) : (∫ x in V, W i j x ∂torusHaar) ≤ t*torusHaar.real V+1/t+
      ((Nat.gcd (a i).step (b j).step:ℝ)/(max (a i).step (b j).step:ℕ))*max 0 (log (m/t)) := by
    let p := a i
    let q := b j
    have integrableK := (cappedKernel_integrable p.step q.step hm).integrableOn (s := V)
    exact (integral_mono (hW i j) integrableK (small_bound _ _)).trans (two_frequency_integral V p.step_pos q.step_pos hm ht)
  have part (i) (hi : i ∈ I) (j) (hj : j ∈ J) : (∫ x in V, W i j x ∂torusHaar) ≤ t*torusHaar.real V+1/t+max 0 (log (m/t))/Λ := by
    apply (bound i j).trans (add_le_add_right _ _)
    have hd : 0 < ((max (a i).step (b j).step:ℕ):ℝ) := by exact_mod_cast ((a i).step_pos.trans_le (le_max_left ..))
    rw [div_eq_inv_mul (max 0 _)]
    apply mul_le_mul_of_nonneg_right _ (le_max_left ..)
    apply (div_le_iff₀ hd).mpr; rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hΛ).mpr ((mul_comm ..).le.trans (hsep i hi j hj))
  have point (x) := capped_pair I J (fun i => ‖positiveSum (a i).points x‖) (fun j => ‖positiveSum (b j).points x‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hm (hc x) ((min_le_left ..).trans (hF x)) ((min_le_right ..).trans (hG x))
  apply (integral_mono_of_nonneg (ae_of_all _ fun x => le_min (norm_nonneg _) (norm_nonneg _))
    (integrable_finsetSum I (fun i _ => integrable_finsetSum J (fun j _ => hW i j))) (ae_of_all _ point)).trans
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum J (fun j _ => hW i j))]
  simp_rw [integral_finsetSum J (fun j _ => hW _ j)]
  apply (sum_le_sum fun i hi => sum_le_sum (fun j hj => part i hi j hj)).trans_eq
  simp only [sum_const,nsmul_eq_mul]
  ring

end Littlewood
