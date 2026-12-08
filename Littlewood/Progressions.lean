module

public import Littlewood.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Littlewood

theorem singleton_decomposition (A : Finset ℤ) :
    ∃ P : ProgressionSum, P.length = A.card ∧ (∀ p ∈ P, p.progression.length = 1) ∧
      ∀ n, value P n = indicator A n := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp [value, indicator]⟩
  | @insert a A ha ih =>
    obtain ⟨P,hP,hl,he⟩ := ih
    let t : Term := ⟨true, ⟨a,1,by decide,1⟩⟩
    have ht : t.progression.points = {a} := by simp [t, AP.points]
    refine ⟨t::P, by simp [hP, ha], ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact hl _ hp
    · intro n
      change t.value n + value P n = _
      rw [he, Term.value, ht]
      by_cases h : n = a
      · subst n; simp [t, indicator, ha]
      · simp [t, indicator, h]

private def phase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)

theorem continuous_fourierSum (A : Finset ℤ) : Continuous (fourierSum A) := by
  unfold fourierSum
  fun_prop

private theorem phase_periodic (n : ℤ) : Function.Periodic (phase n) 1 := by
  intro x
  unfold phase
  have h := Complex.exp_int_mul_two_pi_mul_I (-n)
  push_cast at h ⊢
  rw [show -2*(Real.pi : ℂ)*n*((x:ℂ)+1)*Complex.I =
    -2*(Real.pi : ℂ)*n*x*Complex.I + ((- (n:ℂ))*(2*Real.pi*Complex.I)) by ring,
    Complex.exp_add, h, mul_one]

private theorem periodic_norm (A : Finset ℤ) : Function.Periodic (fun x => ‖fourierSum A x‖) 1 := by
  intro x
  change ‖∑ n ∈ A, phase n (x+1)‖ = ‖∑ n ∈ A, phase n x‖
  simp only [phase_periodic _ x]

private theorem sum_AP (p : AP) (x : ℝ) :
    fourierSum p.points x = phase p.first x * ∑ j ∈ Finset.range p.length, phase j (p.step*x) := by
  change ∑ n ∈ p.points, phase n x = _
  have hinj : Function.Injective (fun j : ℕ => p.first + (j:ℤ)*p.step) := by
    intro i j h
    have hd : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
    exact_mod_cast mul_right_cancel₀ hd (show (i:ℤ)*p.step = (j:ℤ)*p.step by simpa using h)
  rw [AP.points, Finset.sum_image (fun i _ j _ h => hinj h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_fourierSum_AP (p : AP) (x : ℝ) :
    ‖fourierSum p.points x‖ = ‖fourierSum (interval p.length) (p.step*x)‖ := by
  have hu (a : ℤ) (y : ℝ) : ‖phase a y‖ = 1 := by simp [phase, Complex.norm_exp]
  unfold interval
  rw [sum_AP, sum_AP]
  simp [norm_mul, hu]

theorem fourierL1_AP (p : AP) :
    fourierL1 p.points = fourierL1 (interval p.length) := by
  let F (x : ℝ) := ‖fourierSum (interval p.length) x‖
  have hper := periodic_norm (interval p.length)
  have hcont : Continuous F := (continuous_fourierSum _).norm
  have hperiod := hper.intervalIntegral_add_zsmul_eq (p.step : ℤ) 0
    (fun x y => hcont.intervalIntegrable x y)
  have hint : (∫ x in (0:ℝ)..(p.step:ℝ), F x) = p.step * ∫ x in (0:ℝ)..1, F x := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] using hperiod
  have hd : (p.step : ℝ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  unfold fourierL1
  simp_rw [norm_fourierSum_AP p]
  change (∫ x in Ioc (0:ℝ) 1, F (p.step*x)) = ∫ x in Ioc (0:ℝ) 1, F x
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left F hd, mul_zero, mul_one, hint, smul_eq_mul,
    inv_mul_cancel_left₀ hd]

/-- Corollary 4.2 conditional only on the non-progression gap (Theorem 4.1). -/
theorem exact_minimum_of_gap (hgap : ExactGap) :
    ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ A.card →
      fourierL1 (interval A.card) ≤ fourierL1 A ∧
      (fourierL1 (interval A.card) = fourierL1 A ↔ IsProgression A) := by
  obtain ⟨ξ,hξ,N,hN⟩ := hgap
  refine ⟨N, ?_⟩
  intro A hA
  by_cases hp : IsProgression A
  · obtain ⟨p,rfl⟩ := hp
    simp [AP.card_points, fourierL1_AP, IsProgression, show ∃ q : AP, p.points = q.points from ⟨p,rfl⟩]
  · have hh := hN A hA hp
    have hlt : fourierL1 (interval A.card) < fourierL1 A := by linarith
    exact ⟨hlt.le, iff_of_false hlt.ne hp⟩

end Littlewood
