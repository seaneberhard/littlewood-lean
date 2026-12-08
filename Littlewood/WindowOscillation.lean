module

public import Littlewood.SingleDirection

@[expose] public section

/-! The averaging identity and oscillation estimate (2.4) in the
multi-directional induction of Lemma 2.20. -/
noncomputable section
open Finset
namespace Littlewood

def latticeSum (a : Coefficients) (q H : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ range H, a (x-(i:ℤ)*q)

def latticeAverage (a : Coefficients) (q H : ℕ) (x : ℤ) : ℝ := (latticeSum a q H x:ℝ)/H

theorem latticeSum_diff (a : Coefficients) (q H j : ℕ) (x : ℤ) :
    latticeSum a q H x-latticeSum a q H (x-(j:ℤ)*q) = ∑ i ∈ range j, coeffDiff ((H:ℤ)*q) a (x-(i:ℤ)*q) := by
  have step (y : ℤ) : latticeSum a q H y-latticeSum a q H (y-q) = coeffDiff ((H:ℤ)*q) a y := by
    have h := sum_range_succ' (fun i : ℕ => a (y-(i:ℤ)*q)) H
    rw [sum_range_succ] at h
    simp only [Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ,add_mul,one_mul,
      show ∀ z : ℤ, y-(z*q+q) = y-q-z*q by intro; ring] at h
    simp only [latticeSum,coeffDiff_apply,difference]; omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,← ih,← step,Nat.cast_succ,add_mul,one_mul,sub_add_eq_sub_sub]; abel

theorem abs_progression_value (P : ProgressionSum) (x : ℤ) : |value P x| ≤ P.length := by
  induction P with
  | nil => simp [value]
  | cons p P ih =>
    have hp : |p.value x| ≤ 1 := by
      rcases p with ⟨b,p⟩; cases b <;> by_cases h : x ∈ p.points <;> simp [Term.value,indicator,h]
    change |p.value x+value P x| ≤ (List.length (p::P):ℤ)
    have := abs_add_le (p.value x) (value P x); simp only [List.length_cons,Nat.cast_succ]; omega

theorem window_oscillation (a : Coefficients) {q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (P : ProgressionSum) {D : ℝ} (hr : coeffApprox (coeffDiff ((H:ℤ)*q) a) P D) (x : ℤ) (j : ℕ) :
    |latticeAverage a q H x-latticeAverage a q H (x-(j:ℤ)*q)| ≤
      ((j:ℝ)*P.length+Real.sqrt (j*D))/H := by
  let f (i : ℕ) := x-(i:ℤ)*q
  let g := coeffDiff ((H:ℤ)*q) a
  let v (i : ℕ) := (value P (f i):ℝ)
  let e (i : ℕ) := (g (f i):ℝ)-v i
  have hinj : Function.Injective f := by
    intro y z h; change x-(y:ℤ)*q = x-(z:ℤ)*q at h
    exact_mod_cast (mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne') (sub_right_inj.mp h))
  have hE := hr ((range j).image f)
  rw [sum_image (fun _ _ _ _ hh => hinj hh)] at hE
  have hc : (∑ i ∈ range j,e i)^2 ≤ j*(∑ i ∈ range j,(e i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) (range j) (fun _ => 1) e
  have he : |∑ i ∈ range j,e i| ≤ Real.sqrt (j*D) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hc.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)))
  have hv : |∑ i ∈ range j,v i| ≤ j*P.length := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := range j) (fun i _ => (show |v i| ≤ (P.length:ℝ) by dsimp [v]; exact_mod_cast abs_progression_value P (f i)))
  have hsum := congrArg (fun y : ℤ => (y:ℝ)) (latticeSum_diff a q H j x)
  push_cast at hsum
  have split (i : ℕ) : (g (f i):ℝ) = v i + e i := by dsimp [e]; ring
  change _ = ∑ i ∈ range j, (g (f i):ℝ) at hsum
  simp_rw [split,sum_add_distrib] at hsum
  unfold latticeAverage; rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (H:ℝ) by exact_mod_cast hH.le),hsum]
  exact div_le_div_of_nonneg_right (le_trans (abs_add_le ..) (add_le_add hv he)) (by positivity)

/-- Jensen's inequality for the residual obtained by averaging H
approximations. The bound is uniform over all finite portions of the error. -/
theorem averaged_residual_energy (H : ℕ) (hH : 0 < H) (e : ℕ → ℤ → ℝ) {D : ℝ}
    (h : ∀ i ∈ range H, ∀ X : Finset ℤ, (∑ x ∈ X, e i x ^2) ≤ D) (X : Finset ℤ) :
    (∑ x ∈ X, ((∑ i ∈ range H, e i x)/H)^2) ≤ D := by
  have h₁ (x : ℤ) : (∑ i ∈ range H, e i x)^2 ≤ H*∑ i ∈ range H,e i x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) (range H) (fun _ => 1) (fun i => e i x)
  have h₂ := sum_le_sum (s := X) (fun x _ => h₁ x)
  rw [← mul_sum,sum_comm (s := X)] at h₂
  have h₃ := sum_le_sum (fun i hi => h i hi X)
  simp only [sum_const,card_range,nsmul_eq_mul] at h₃
  simp_rw [div_pow,← sum_div]; apply (div_le_iff₀ (by exact_mod_cast (pow_pos hH 2) : 0 < (H:ℝ)^2)).mpr
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg H)]

end Littlewood
