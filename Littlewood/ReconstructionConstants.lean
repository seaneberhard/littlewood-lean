module

public import Littlewood.HeavyConclusion

@[expose] public section

/-! Uniform constants in the last two lemmas of Section 3. Class counts
may depend on l and κ, but multiply only terms tending to zero. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Littlewood

theorem residual_scale_budget {k K : ℕ} (hk : k ≤ K) {E κ l : ℝ} (hE : 0 < E) (hκ : 0 ≤ κ) (hl : 0 < l)
    (hc : κ ≤ 1/((2:ℝ)^(2*K)*E*l^4)) : (2:ℝ)^k*sqrt (E*κ) ≤ 1/l^2 := by
  have hpow : (2:ℝ)^k ≤ 2^K := pow_le_pow_right₀ (by norm_num) hk
  apply (mul_le_mul_of_nonneg_right hpow (sqrt_nonneg _)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hE.le hκ)]
  have hp := (le_div_iff₀ (show 0 < (2:ℝ)^(2*K)*E*l^4 by positivity)).mp hc
  rw [show 2*K=K*2 by omega,pow_mul] at hp
  rw [div_pow,one_pow,← pow_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  convert hp using 1
  ring

/-- Every dependence on the total number of light indices, which can
be very large, vanishes at fixed l as t tends to infinity. -/
theorem light_correlation_budget (N : ℕ) {l : ℝ} (hl : 0 < l) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s → ∀ X : ℕ, (X:ℝ) ≤ 2*s →
      (N:ℝ)*(sqrt (e n*s^2)+2*sqrt (sqrt (X*(e n*s)))*sqrt (2*s)) ≤ s/l^2 ∧
      2*(N:ℝ)^3*sqrt (X*(e n*s)) ≤ s/l^2 := by
  let a (n : ℕ) := |e n|
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a] using he.abs
  have hb : Tendsto (fun n => sqrt (2*a n)) atTop (𝓝 0) := by simpa using (tendsto_const_nhds.mul ha : Tendsto (fun n => (2:ℝ)*a n) _ _).sqrt
  have z₁ : Tendsto (fun n => (N:ℝ)*(sqrt (a n)+2*sqrt (sqrt (2*a n))*sqrt 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (ha.sqrt.add ((tendsto_const_nhds.mul hb.sqrt).mul_const (sqrt 2))) :
      Tendsto (fun n => (N:ℝ)*(sqrt (a n)+2*sqrt (sqrt (2*a n))*sqrt 2)) _ _)
  have z₂ : Tendsto (fun n => (2*(N:ℝ)^3)*sqrt (2*a n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hb : Tendsto (fun n => (2*(N:ℝ)^3)*sqrt (2*a n)) _ _)
  have hpos : 0 < 1/l^2 := by positivity
  filter_upwards [z₁.eventually_lt_const hpos,z₂.eventually_lt_const hpos] with n h₁ h₂ s hs X hx
  have he' : e n ≤ a n := le_abs_self _
  have hroot : sqrt (X*(e n*s)) ≤ sqrt (2*a n)*s := by
    calc
      _ ≤ sqrt ((2*a n)*s^2) := sqrt_le_sqrt (by
        calc
          _ ≤ X*(a n*s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hs.le) (Nat.cast_nonneg _)
          _ ≤ (2*s)*(a n*s) := mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) hs.le)
          _ = _ := by ring)
      _ = _ := by rw [sqrt_mul (by dsimp [a]; positivity),sqrt_sq hs.le]
  have hroot' : sqrt (sqrt (X*(e n*s)))*sqrt (2*s) ≤ sqrt (sqrt (2*a n))*sqrt 2*s := by
    apply (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hroot) (sqrt_nonneg _)).trans_eq
    rw [sqrt_mul (sqrt_nonneg (2*a n)) s,sqrt_mul (by norm_num : (0:ℝ) ≤ 2) s]
    nlinarith only [congrArg (fun z : ℝ => sqrt (sqrt (2*a n))*sqrt 2*z) (sq_sqrt hs.le)]
  have hp : sqrt (e n*s^2) ≤ sqrt (a n)*s := by
    apply (sqrt_le_sqrt (mul_le_mul_of_nonneg_right he' (sq_nonneg s))).trans_eq
    rw [sqrt_mul (abs_nonneg _),sqrt_sq hs.le]
  constructor
  · calc
      _ ≤ (N:ℝ)*(sqrt (a n)+2*sqrt (sqrt (2*a n))*sqrt 2)*s := by
        have H := mul_le_mul_of_nonneg_left (add_le_add hp (mul_le_mul_of_nonneg_left hroot' (by norm_num : (0:ℝ) ≤ 2))) (Nat.cast_nonneg N)
        convert H using 1 <;> ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₁.le hs.le).trans_eq (by ring)
  · calc
      _ ≤ (2*(N:ℝ)^3*sqrt (2*a n))*s := by
        apply (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 2*(N:ℝ)^3)).trans_eq; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₂.le hs.le).trans_eq (by ring)

/-- Scalar inputs to heavy_class_selection after the finite-family
correlation errors have been absorbed. -/
theorem final_class_parameters {J l s e : ℝ} (hJ : 1 ≤ J) (hl : 2 ≤ l) (hlarge : 4*J+2 ≤ l)
    (hs : 0 < s) (N X : ℕ)
    (h₁ : (N:ℝ)*(sqrt (e*s^2)+2*sqrt (sqrt (X*(e*s)))*sqrt (2*s)) ≤ s/l^2)
    (h₂ : 2*(N:ℝ)^3*sqrt (X*(e*s)) ≤ s/l^2) :
    let R := J*s/l^2
    let Z := J*s/l^4
    let V := 2*s/l^2
    let α := 16*(J+1)*s/l^2
    2*R+2*Z < s ∧ R+2*((V+sqrt Z*sqrt (2*s))+N*(sqrt (e*s^2)+2*sqrt (sqrt (X*(e*s)))*sqrt (2*s))) ≤ α ∧
    2*(2*R+2*Z)+2*(N:ℝ)^3*sqrt (X*(e*s)) ≤ α := by
  dsimp only
  have hlp : 0 < l := by linarith
  have hJp : 0 ≤ J := by linarith
  let d := s/l^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hds : d*l^2=s := div_mul_cancel₀ _ (by positivity)
  have hR : J*s/l^2 = J*d := by dsimp [d]; ring
  have hZ : J*s/l^4 ≤ J*d := by
    rw [← hR]; apply div_le_div_of_nonneg_left (mul_nonneg hJp hs.le) (by positivity)
    nlinarith only [sq_nonneg (l^2-1),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 2]
  have hV : sqrt (J*s/l^4)*sqrt (2*s) ≤ (J+1)*d := by
    rw [← sqrt_mul (by positivity : 0 ≤ J*s/l^4)]
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    dsimp [d]
    calc
      _ = (2*J)*(s/l^2)^2 := by ring
      _ ≤ (J+1)^2*(s/l^2)^2 := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg J]) (sq_nonneg _)
      _ = _ := by ring
  change _ ≤ d at h₁ h₂
  have small : 4*J*d < s := by
    rw [← hds]; apply (mul_lt_mul_iff_left₀ hd).mpr (by nlinarith only [hl,hlarge,sq_nonneg (l-1)]) |>.trans_eq (mul_comm ..)
  have halpha : 16*(J+1)*s/l^2=16*(J+1)*d := by dsimp [d]; ring
  rw [hR,halpha]
  have two : 2*s/l^2=2*d := by dsimp [d]; ring
  rw [two]
  exact ⟨by linarith only [small,hZ],by nlinarith only [h₁,hV,hd,mul_nonneg hJp hd.le],
    by nlinarith only [h₂,hZ,hd,mul_nonneg hJp hd.le]⟩

end Littlewood
