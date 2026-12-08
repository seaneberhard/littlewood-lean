module

public import Littlewood.BoundaryRuns

@[expose] public section

/-! One-directional smoothing of an indicator. Among the middle thresholds
of a sliding window, choose one with few changes along the lattice. -/
noncomputable section
open Finset
open scoped symmDiff
namespace Littlewood

def indicatorBit (A : Finset ℤ) (x : ℤ) : ℕ := if x ∈ A then 1 else 0

def windowCount (A : Finset ℤ) (q H : ℕ) (x : ℤ) : ℕ :=
  ∑ i ∈ range H, indicatorBit A (x-(i:ℤ)*q)

def windowLayer (A : Finset ℤ) (q H k : ℕ) : Finset ℤ :=
  ((range H).biUnion (fun i => shiftSet A ((i:ℤ)*q))).filter (fun x => k < windowCount A q H x)

theorem mem_windowLayer (A : Finset ℤ) (q H k : ℕ) (x : ℤ) :
    x ∈ windowLayer A q H k ↔ k < windowCount A q H x := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro hx; apply mem_filter.mpr; refine ⟨?_,hx⟩
    by_contra hn; have he (i : ℕ) (hi : i ∈ range H) : indicatorBit A (x-(i:ℤ)*q) = 0 := by
      apply if_neg; intro h; exact hn (mem_biUnion.mpr ⟨i,hi,(mem_shiftSet ..).mpr h⟩)
    have hz : windowCount A q H x = 0 := sum_eq_zero he; omega

theorem window_shift_identity (A : Finset ℤ) (q H : ℕ) (x : ℤ) :
    windowCount A q H x+indicatorBit A (x-(H:ℤ)*q) = windowCount A q H (x-q)+indicatorBit A x := by
  have h := sum_range_succ' (fun i : ℕ => indicatorBit A (x-(i:ℤ)*q)) H
  rw [sum_range_succ] at h
  simp only [Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ,add_mul,one_mul] at h
  simpa only [windowCount,show ∀ y : ℤ, x-(y*q+q) = x-q-y*q by intro; ring] using h

private theorem layer_change {A : Finset ℤ} {q H k : ℕ} {x : ℤ}
    (hx : x ∈ windowLayer A q H k ∆ shiftSet (windowLayer A q H k) q) :
    x ∈ A ∆ shiftSet A ((H:ℤ)*q) ∧ k = min (windowCount A q H x) (windowCount A q H (x-q)) := by
  simp only [mem_symmDiff,mem_shiftSet,mem_windowLayer] at hx ⊢
  have h := window_shift_identity A q H x
  unfold indicatorBit at h
  by_cases ha : x ∈ A <;> by_cases hb : x-(H:ℤ)*q ∈ A <;> simp [ha,hb] at h ⊢ <;> omega

theorem window_total_changes (A : Finset ℤ) (q H : ℕ) (J : Finset ℕ) :
    ∑ k ∈ J, (windowLayer A q H k ∆ shiftSet (windowLayer A q H k) q).card ≤ (A ∆ shiftSet A ((H:ℤ)*q)).card := by
  let D (k : ℕ) := windowLayer A q H k ∆ shiftSet (windowLayer A q H k) q
  have h := card_le_card_of_injOn (s := J.sigma D) (t := A ∆ shiftSet A ((H:ℤ)*q)) (fun p => p.2)
    (fun p hp => (layer_change (mem_sigma.mp hp).2).1) (by
      rintro ⟨k,x⟩ hx ⟨l,y⟩ hy he
      change x = y at he; subst y
      have hk := (layer_change (mem_sigma.mp hx).2).2
      have hl := (layer_change (mem_sigma.mp hy).2).2
      dsimp only at hk hl; exact congrArg (fun j => (⟨j,x⟩ : (i : ℕ) × ℤ)) (hk.trans hl.symm))
  simpa [D] using h

/-- Every middle threshold has small error if the original set has small
differences at the multiples of q making up the window. -/
theorem window_layer_error (A : Finset ℤ) (q h k : ℕ) (hk₁ : h ≤ k) (hk₂ : k < 3*h) :
    h*(A ∆ windowLayer A q (4*h) k).card ≤
      ∑ i ∈ range (4*h), (A ∆ shiftSet A ((i:ℤ)*q)).card := by
  let H := 4*h
  let D := A ∆ windowLayer A q H k
  let F (i : ℕ) := A ∆ shiftSet A ((i:ℤ)*q)
  have pt (x : ℤ) (hx : x ∈ D) : h ≤ ∑ i ∈ range H, if x ∈ F i then (1:ℕ) else 0 := by
    change x ∈ A ∆ windowLayer A q H k at hx
    simp only [mem_symmDiff,mem_windowLayer] at hx
    by_cases ha : x ∈ A
    · have hw : windowCount A q H x ≤ k := by apply le_of_not_gt; tauto
      have he (i : ℕ) : (if x ∈ F i then (1:ℕ) else 0) + indicatorBit A (x-(i:ℤ)*q) = 1 := by
        by_cases hs : x-(i:ℤ)*q ∈ A <;> simp [F,mem_symmDiff,indicatorBit,mem_shiftSet,ha,hs]
      have H' := sum_congr (s₁ := range H) rfl (fun i _ => he i)
      simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at H'
      change _ + windowCount A q H x = H at H'; have hH : H = 4*h := rfl; omega
    · have hw : k < windowCount A q H x := by tauto
      have he (i : ℕ) : (if x ∈ F i then (1:ℕ) else 0) = indicatorBit A (x-(i:ℤ)*q) := by simp [F,mem_symmDiff,indicatorBit,mem_shiftSet,ha]
      simp_rw [he]; exact hk₁.trans hw.le
  have H₁ := sum_le_sum pt
  simp only [sum_const,nsmul_eq_mul] at H₁; rw [sum_comm] at H₁
  have H₂ (i : ℕ) : (∑ x ∈ D, if x ∈ F i then (1:ℕ) else 0) ≤ (F i).card := by
    rw [← sum_filter]; simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (card_le_card (show D.filter (· ∈ F i) ⊆ F i from fun _ h => (mem_filter.mp h).2))
  rw [mul_comm]; exact H₁.trans (sum_le_sum fun i _ => H₂ i)

theorem rounded_window (A : Finset ℤ) (q h : ℕ) (hq : 0 < q) (hh : 0 < h) {D : ℝ}
    (hp : ∀ i ≤ 4*h, ((A ∆ shiftSet A ((i:ℤ)*q)).card:ℝ) ≤ D) :
    ∃ (B : Finset ℤ) (P : ProgressionSum), (P.length:ℝ)*(2*h) ≤ D ∧
      ((A ∆ B).card:ℝ) ≤ 4*D ∧ (∀ u ∈ P, u.progression.step = q) ∧ ∀ x, value P x = indicator B x := by
  let J := Ico h (3*h)
  have hj : J.card = 2*h := by simp [J]; omega
  have hn : J.Nonempty := card_pos.mp (by rw [hj]; omega)
  let cost (k : ℕ) := (windowLayer A q (4*h) k ∆ shiftSet (windowLayer A q (4*h) k) q).card
  obtain ⟨k,hk,hmin⟩ := J.exists_min_image cost hn
  obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
  obtain ⟨P,hpN,hstep,hval⟩ := boundary_progression_sum (windowLayer A q (4*h) k) q hq
  refine ⟨_,P,?_,?_,hstep,hval⟩
  · have hcost := (sum_le_sum hmin).trans (window_total_changes A q (4*h) J)
    simp only [sum_const,nsmul_eq_mul,hj] at hcost
    rw [hpN]; change (cost k:ℝ)*(2*h) ≤ _
    apply le_trans _ (hp (4*h) le_rfl); exact_mod_cast (show cost k*(2*h) ≤ _ from (Nat.mul_comm ..) ▸ hcost)
  · have H := window_layer_error A q h k hk₁ hk₂
    have hu := sum_le_sum (fun i (hi : i ∈ range (4*h)) => hp i (mem_range.mp hi).le)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
    have H' : (h:ℝ)*((A ∆ windowLayer A q (4*h) k).card:ℝ) ≤ ∑ i ∈ range (4*h), ((A ∆ shiftSet A ((i:ℤ)*q)).card:ℝ) := by exact_mod_cast H
    push_cast at H'; apply le_of_mul_le_mul_left _ (by exact_mod_cast hh : (0:ℝ) < h)
    linarith only [H',hu]

end Littlewood
