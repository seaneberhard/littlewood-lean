module

public import Littlewood.ApproximatePeriods
public import Littlewood.BooleanProgressions

@[expose] public section

/-! Represent an indicator by progressions starting at its changes along
a lattice. Opposite signs at adjacent changes cancel by telescoping. -/
noncomputable section
open Finset
open scoped symmDiff
namespace Littlewood

def shiftSet (B : Finset ℤ) (s : ℤ) := B.image (·+s)

theorem mem_shiftSet (B : Finset ℤ) (s n : ℤ) : n ∈ shiftSet B s ↔ n-s ∈ B := by
  constructor
  · rintro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; simpa using hx
  · intro h; exact mem_image.mpr ⟨n-s,h,by simp⟩

theorem shiftEnergy_indicator (A : Finset ℤ) (s : ℤ) :
    shiftEnergy (indicator A) A s = (A ∆ shiftSet A s).card := by
  let X := A ∪ shiftSet A s
  have term (n : ℤ) : ((difference s (indicator A) n:ℤ):ℝ)^2 = if n ∈ A ∆ shiftSet A s then 1 else 0 := by
    by_cases h : n ∈ A <;> by_cases h' : n-s ∈ A <;> simp [difference,indicator,mem_symmDiff,mem_shiftSet,h,h']
  change (∑ n ∈ X, _) = _
  simp_rw [term,← sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
  have he : X.filter (fun n => n ∈ A ∆ shiftSet A s) = A ∆ shiftSet A s := by
    ext n; simp [X,mem_symmDiff]; tauto
  rw [he]

theorem lattice_ray_step {q : ℕ} (hq : 0 < q) (x y : ℤ) :
    (if y ≤ x ∧ (q:ℤ) ∣ x-y then (1:ℤ) else 0) -
    (if y+q ≤ x ∧ (q:ℤ) ∣ x-(y+q) then 1 else 0) = if x = y then 1 else 0 := by
  have equiv : (q:ℤ) ∣ x-(y+q) ↔ (q:ℤ) ∣ x-y := by rw [sub_add_eq_sub_sub]; exact dvd_sub_self_right
  simp only [equiv]
  by_cases hxy : x = y
  · subst x; simp [show ¬ y+(q:ℤ) ≤ y by omega]
  by_cases hd : (q:ℤ) ∣ x-y
  · obtain ⟨k,hk⟩ := hd
    have he : y ≤ x ↔ y+(q:ℤ) ≤ x := by
      constructor
      · intro h; have hpos : 0 < (q:ℤ)*k := by omega
        have hk' : 0 < k := pos_of_mul_pos_right hpos (by positivity)
        have hv := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega) (Int.natCast_nonneg q)
        omega
      · omega
    simp [hxy,show (q:ℤ) ∣ x-y from ⟨k,hk⟩,he]
  · simp [hd,hxy]

theorem boundary_progression_sum (B : Finset ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ P : ProgressionSum, P.length = (B ∆ shiftSet B q).card ∧ (∀ u ∈ P, u.progression.step = q) ∧
      ∀ x, value P x = indicator B x := by
  classical
  let T := shiftSet B q
  let N := (B ∪ {0}).max' ⟨0,by simp⟩+1
  let p (y : ℤ) := AP.segment q hq y y N
  let term (y : ℤ) : Term := ⟨decide (y ∈ B),p y⟩
  let F := B ∆ T
  let P := F.toList.map term
  refine ⟨P,by simp [P,F,T],?_,?_⟩
  · intro u hu; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu; exact AP.segment_step q hq y y N
  intro x
  let r (y : ℤ) := indicator (p y).points x
  have H : (∑ y ∈ B, r y)-(∑ y ∈ T, r y) = indicator B x := by
    dsimp only [T,shiftSet]; rw [sum_image (fun a _ b _ h => add_right_cancel h),← sum_sub_distrib]
    by_cases hx : x < N
    · have h (y : ℤ) : r y-r (y+q) = if x = y then 1 else 0 := by
        simpa only [r,p,indicator,AP.mem_segment,hx,true_and] using lattice_ray_step hq x y
      simp_rw [h]; simp [indicator]
    · have h (y : ℤ) : r y = 0 := by simp [r,p,indicator,AP.mem_segment,hx]
      have hB : x ∉ B := by
        intro h'; have hh := le_max' (B ∪ {0}) x (mem_union_left _ h')
        dsimp [N] at hx; omega
      simp [h,indicator,hB]
  have hrewrite : value P x = ∑ y ∈ F, (term y).value x := by simp [P,value,Function.comp_def]
  rw [hrewrite,← H]
  have hf : F = (B \ T) ∪ (T \ B) := rfl
  rw [hf,sum_union (by exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1))]
  have e₁ : (∑ y ∈ B \ T, (term y).value x) = ∑ y ∈ B \ T,r y := sum_congr rfl (fun y hy => by simp [term,Term.value,(mem_sdiff.mp hy).1,r])
  have e₂ : (∑ y ∈ T \ B, (term y).value x) = -(∑ y ∈ T \ B,r y) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun y hy => by simp [term,Term.value,(mem_sdiff.mp hy).2,r])
  rw [e₁,e₂]
  have h₁ := sum_sdiff (f := r) (inter_subset_left (s₁ := B) (s₂ := T))
  have h₂ := sum_sdiff (f := r) (inter_subset_right (s₁ := B) (s₂ := T))
  have e (X Y : Finset ℤ) : X \ (X ∩ Y) = X \ Y := by ext; simp
  rw [e] at h₁; rw [inter_comm,e] at h₂
  rw [inter_comm] at h₂
  omega

end Littlewood
