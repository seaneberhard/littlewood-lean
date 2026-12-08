module

public import Littlewood.WindowOscillation

@[expose] public section

/-! Parameter choice for the local and long-range oscillation bounds in
the block induction. All constants precede the scale t. -/
noncomputable section
namespace Littlewood

private def oscillationBudget (c R M Λ u : ℝ) :=
  (2/c)*(u*R*M+Real.sqrt (u*R*Λ))

private theorem budget_at_scale {c R M Λ u t : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hu : 0 ≤ u) (ht : 0 < t) {H n : ℕ} (hH : c*t ≤ 2*H) (hn : (n:ℝ) ≤ u*R*t) :
    ((n:ℝ)*M+Real.sqrt (n*(Λ*t)))/H ≤ oscillationBudget c R M Λ u := by
  have hp : (0:ℝ) < H := by nlinarith only [hH,mul_pos hc ht]
  have sq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn (mul_nonneg hΛ ht.le))
  have eq : u*R*t*(Λ*t) = (u*R*Λ)*t^2 := by ring
  rw [eq,Real.sqrt_mul (x := u*R*Λ) (by positivity) (t^2),Real.sqrt_sq ht.le] at sq
  let F := u*R*M+Real.sqrt (u*R*Λ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbound : n*M+Real.sqrt (n*(Λ*t)) ≤ F*t := by
    dsimp [F]; linarith only [sq,mul_le_mul_of_nonneg_right hn hM]
  apply (div_le_iff₀ hp).mpr; change _ ≤ (2/c)*F*H
  apply hbound.trans
  rw [show F*t = (2/c)*F*(c*t/2) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hH]) (by positivity)

/-- Given a bound R on Q/q and bounds on progression counts, energy and
the exceptional sets, one short block length handles both oscillation
budgets. H is the original difference window. -/
theorem choose_block_scale {c R M Λ Z : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (m J : ℕ) :
    ∃ (N : ℕ) (K t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t →
    ∃ h : ℕ, 0 < h ∧ 8*m ≤ h ∧ (h:ℝ) ≤ t ∧
      (∀ X : ℕ, (X:ℝ) ≤ Z*t → h*J+2*X ≤ h*N) ∧
      (∀ n : ℕ, (n:ℝ) ≤ (2*h)*R → ((n:ℝ)*M+Real.sqrt (n*(Λ*t)))/⌊c*t⌋₊ ≤ 1/16) ∧
      ∀ n : ℕ, (n:ℝ) ≤ ((N:ℝ)+2)*h*R → ((n:ℝ)*M+Real.sqrt (n*(Λ*t)))/⌊c*t⌋₊ ≤ K := by
  let F (x : ℝ) := oscillationBudget c R M Λ (2*x)
  have cont : Continuous F := by dsimp [F,oscillationBudget]; fun_prop
  obtain ⟨δ,hδ,small⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) (1/16) (by norm_num)
  let α := min (δ/2) 1
  have hα : 0 < α := lt_min (by linarith) zero_lt_one
  have hα' : α ≤ 1 := min_le_right .. 
  have hlocal : F α ≤ 1/16 := by
    have hdist : dist α 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hα]; have := min_le_left (δ/2) (1:ℝ); dsimp [α]; linarith
    have he := small hdist
    rw [show F 0 = 0 by simp [F,oscillationBudget],Real.dist_eq,sub_zero] at he
    exact (le_abs_self _).trans he.le
  let N := J+⌈4*Z/α⌉₊
  let K := oscillationBudget c R M Λ ((N:ℝ)+2)
  refine ⟨N,K,max (2/c) ((8*(m:ℝ)+2)/α),?_⟩
  intro t ht₀ ht
  have Hc := (div_le_iff₀ hc).mp ((le_max_left ..).trans ht₀)
  have Hα := (div_le_iff₀ hα).mp ((le_max_right ..).trans ht₀)
  let h := ⌊α*t⌋₊
  have he : (h:ℝ) ≤ α*t := Nat.floor_le (mul_nonneg hα.le ht.le)
  have hh : α*t < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 0 < h := by
    by_contra! hz; rw [show h = 0 by omega,Nat.cast_zero] at hh
    nlinarith only [Hα,hh,(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hS : 8*m ≤ h := by exact_mod_cast (show 8*(m:ℝ) ≤ h by linarith)
  have hs : (h:ℝ) ≤ t := he.trans (by simpa using mul_le_mul_of_nonneg_right hα' ht.le)
  have hd : α*t ≤ 2*(h:ℝ) := by nlinarith only [hh,Hα,(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hw : c*t ≤ 2*(⌊c*t⌋₊:ℝ) := by have := Nat.lt_floor_add_one (c*t); linarith
  refine ⟨h,hn,hS,hs,?_,?_,?_⟩
  · intro X hX
    have he := (div_le_iff₀ hα).mp (Nat.le_ceil (4*Z/α))
    have hz : 0 ≤ (⌈4*Z/α⌉₊:ℝ) := by positivity
    dsimp [N]; exact_mod_cast (show (h:ℝ)*J+2*X ≤ h*((J:ℝ)+⌈4*Z/α⌉₊) by
      linarith only [mul_le_mul_of_nonneg_right he ht.le,mul_le_mul_of_nonneg_right hd hz,hX])
  · intro n hl; apply le_trans _ hlocal
    apply budget_at_scale hc hR hM hΛ (by positivity) ht hw
    nlinarith only [hl,mul_le_mul_of_nonneg_right he hR]
  · intro n hl; apply budget_at_scale hc hR hM hΛ (by positivity) ht hw
    have H := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N:ℝ)+2)
    nlinarith only [hl,mul_le_mul_of_nonneg_right H hR]

end Littlewood
