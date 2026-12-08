module

public import Littlewood.TwoFrequencies
public import Littlewood.CauchyKernel

@[expose] public section

/-! Apply the reciprocal-kernel estimate of Lemma 2.26 to the actual
Fourier sums of progressions, including at zeros of the denominators. -/
noncomputable section
open Finset MeasureTheory
namespace Littlewood

theorem progression_geom_sum (p : AP) (x : Torus) :
    positiveSum p.points x = fourier p.first x * ∑ j ∈ range p.length, (fourier (p.step:ℤ) x)^j := by
  classical
  rw [positiveSum,trigPoly_apply,AP.points,sum_image,mul_sum]
  · apply sum_congr rfl; intro j hj
    clear hj
    rw [one_mul,fourier_add]
    congr 1
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,fourier_add,pow_succ,ih]
  · intro i _ j _ h
    have e : (i:ℤ)*p.step = (j:ℤ)*p.step := by simpa using h
    exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast p.step_pos.ne' : (p.step:ℤ) ≠ 0) e)

theorem progression_kernel_bounds (p : AP) (x : Torus) :
    ‖positiveSum p.points x‖ ≤ p.length ∧ ‖positiveSum p.points x‖ * (2*‖p.step • x‖) ≤ 1 := by
  rw [progression_geom_sum,norm_mul,norm_character,one_mul]
  let z := fourier (p.step:ℤ) x
  have hz : ‖z‖ = 1 := norm_character .. 
  have tri := norm_sum_le (range p.length) (fun j => z^j)
  simp only [norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at tri
  refine ⟨tri,?_⟩
  have e : fourier (-1) (-(p.step • x)) = z := by simp only [fourier_apply,neg_one_zsmul,neg_neg,natCast_zsmul,z]
  have chord := (fourier_chord_bounds (-(p.step • x))).1
  rw [e,norm_neg,norm_sub_rev] at chord
  have bound : ‖∑ j ∈ range p.length, z^j‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (z^p.length) 1
  nlinarith only [mul_le_mul_of_nonneg_left chord (norm_nonneg (∑ j ∈ range p.length, z^j)),bound]

theorem progression_minimum_le (p q : AP) (x : Torus) :
    min ‖positiveSum p.points x‖ ‖positiveSum q.points x‖ ≤
      cappedTwoFrequency p.step q.step (min (p.length:ℝ) q.length) x := by
  obtain ⟨hp,hp'⟩ := progression_kernel_bounds p x
  obtain ⟨hq,hq'⟩ := progression_kernel_bounds q x
  have size := min_le_min hp hq
  let u := max ‖p.step • x‖ ‖q.step • x‖
  change _ ≤ (if u = 0 then _ else min _ (1/(2*u)))
  split
  · exact size
  · rename_i hu
    have hup : 0 < u := lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left ..)) (Ne.symm hu)
    refine le_min size ((le_div_iff₀ (mul_pos (by norm_num) hup)).mpr ?_)
    rcases le_total ‖p.step • x‖ ‖q.step • x‖ with h|h
    · rw [show u = ‖q.step • x‖ from max_eq_right h]
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans hq'
    · rw [show u = ‖p.step • x‖ from max_eq_left h]
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans hp'

theorem progression_pair_overlap (p q : AP) (V : Set Torus) {t : ℝ} (ht : 0 < t) :
    (∫ x in V, min ‖positiveSum p.points x‖ ‖positiveSum q.points x‖ ∂torusHaar) ≤
      t*torusHaar.real V+1/t+((p.step.gcd q.step:ℝ)/(max p.step q.step:ℕ))*max 0 (Real.log (min (p.length:ℝ) q.length/t)) := by
  have iF := (cappedKernel_integrable p.step q.step (le_min (Nat.cast_nonneg p.length) (Nat.cast_nonneg q.length))).integrableOn (s := V)
  exact (integral_mono_of_nonneg (ae_of_all _ fun x => le_min (norm_nonneg _) (norm_nonneg _)) iF
    (ae_of_all _ (progression_minimum_le p q))).trans (two_frequency_integral V p.step_pos q.step_pos
      (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht)

end Littlewood
