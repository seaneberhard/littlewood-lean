module

public import Littlewood.PrefixMultiplier

@[expose] public section

/-! The scale floor of Proposition 2.8 for Fourier polynomials. -/
noncomputable section
open MeasureTheory Real
namespace Littlewood

private theorem damped_sq (a s : ℝ) (hs : 0 < s) :
    (exp (-kernel a s/2)*a)^2 ≤ s^2*kernel a s := by
  let z := 1+(a/s)^2
  have hz : 0 < z := by dsimp [z]; positivity
  have h : (exp (-kernel a s/2))^2 = z⁻¹ := by
    rw [sq,← exp_add,show -kernel a s/2 + -kernel a s/2 = -kernel a s by ring,exp_neg,kernel,exp_log hz]
  rw [mul_pow,h]
  calc
    _ = s^2*(1-z⁻¹) := by dsimp [z]; field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hz) (sq_nonneg s)

theorem damping_factor (g : C(Torus,ℂ)) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ u : C(Torus,ℂ), (∀ n : ℤ, n < 0 → fourierCoeff u n = 0) ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ scaleMass torusHaar g s/s+2*ε ∧
      (∫ x, ‖u x*g x‖^2 ∂torusHaar) ≤ s*scaleMass torusHaar g s := by
  let F : C(Torus,ℝ) := ⟨fun x => kernel ‖g x‖ s,by unfold kernel; apply Continuous.log (by fun_prop); intro x; positivity⟩
  obtain ⟨u,hu,hab,hdist⟩ := continuous_outer_approx F (fun x => kernel_nonneg _ _) hε
  have hi := F.continuous.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  refine ⟨u,hu,fun x => (hab x).2.trans (exp_le_one_iff.mpr (by have := kernel_nonneg ‖g x‖ s; change -kernel _ _/2 ≤ 0; linarith)),?_,?_⟩
  · unfold scaleMass; rw [mul_div_cancel_left₀ _ hs.ne']; exact hdist
  · have hm := integral_mono ((cm_l2 (u*g)).integrable_norm_pow (p := 2) (by decide)) (hi.const_mul (s^2)) (fun x => by
      change ‖u x*g x‖^2 ≤ s^2*F x; rw [norm_mul]
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hab x).2 (norm_nonneg _)) 2).trans (damped_sq _ _ hs))
    change (∫ x, ‖u x*g x‖^2 ∂torusHaar) ≤ ∫ x,s^2*F x ∂torusHaar at hm
    rw [integral_const_mul] at hm
    exact hm.trans_eq (by unfold scaleMass; dsimp [F]; ring)

/-- The constants agree with Proposition 2.8. No bound on individual integer
coefficients is needed, including the coefficient at the first crossing. -/
theorem polynomial_scale_floor (S : Finset ℤ) (a : ℤ → ℂ) (b : ℤ → ℤ) (m : ℤ) {s α : ℝ}
    (hα : 0 ≤ α) (hs : 64*(1+α) ≤ s) (hcross : s ≤ prefixEnergy S b m)
    (hfit : (∑ n ∈ freqPrefix S m, ‖a n-(b n:ℂ)‖^2) ≤ α) :
    1/64 ≤ scaleMass torusHaar (trigPoly S a) s := by
  let H := scaleMass torusHaar (trigPoly S a) s
  have hs₀ : 0 < s := by linarith
  obtain ⟨k,_,hkm,hE,hL⟩ := prefix_crossing S b (by linarith : 1 ≤ s) hcross
  let E := prefixEnergy S b k
  have hfit' : (∑ i ∈ freqPrefix S k, ‖a i-(b i:ℂ)‖^2) ≤ α := by
    apply le_trans _ hfit
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => sq_nonneg _)
    intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.trans hkm⟩
  by_contra hbad
  have hH : H < 1/64 := lt_of_not_ge hbad
  obtain ⟨u,hu,hbound,hdist,hdamp⟩ := damping_factor (trigPoly S a) (ε := 1/(128*s)) hs₀ (by positivity)
  have hnear : (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ 1/(32*s) := by
    apply hdist.trans
    change H/s + 2*(1/(128*s)) ≤ _
    calc
      _ ≤ (1/64)/s + 2*(1/(128*s)) := by gcongr
      _ = _ := by field_simp; ring
  have hsmall := mul_le_mul hL hnear (integral_nonneg fun _ => sq_nonneg _) (by change 0 ≤ 4*s*E; have : 0 ≤ E := hs₀.le.trans hE; positivity)
  have hsimp : (4*s*E)*(1/(32*s)) = E/8 := by field_simp; ring
  rw [show prefixEnergy S b k = E from rfl,hsimp] at hsmall
  have hh := prefix_multiplier_bound S a b k u hbound hu
  change E ≤ _ at hh
  have htot := hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdamp hfit') hsmall) (by norm_num))
  change E ≤ 3*(s*H+α+E/8) at htot
  change s ≤ E at hE
  nlinarith only [hE,htot,hs,hs₀,mul_le_mul_of_nonneg_left hH.le hs₀.le]

end Littlewood
