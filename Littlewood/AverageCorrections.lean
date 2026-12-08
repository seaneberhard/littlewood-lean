module

public import Littlewood.ProgressionVariation
public import Littlewood.WindowOscillation

@[expose] public section

/-! Assemble the H signed progression approximations into the smooth
average, a bounded progression correction and a residual of controlled
energy. All terms refer to the same choice of approximation. -/
noncomputable section
open Finset
namespace Littlewood

def progressionCoeffs (P : ProgressionSum) : Coefficients := (P.map termCoeffs).sum

@[simp] theorem progressionCoeffs_apply (P : ProgressionSum) (x : ℤ) : progressionCoeffs P x = value P x := by
  induction P with
  | nil => simp [progressionCoeffs,value]
  | cons u P ih => change (termCoeffs u+progressionCoeffs P) x = u.value x+value P x; simp [ih,termCoeffs]

private theorem flatMap_value {α : Type*} (l : List α) (T : α → ProgressionSum) (x : ℤ) :
    value (l.flatMap T) x = (l.map (fun j => value (T j) x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,show value (T a++l.flatMap T) x = value (T a) x + value (l.flatMap T) x by simp [value],ih]; rfl

/-- The integer B is the common denominator in the rounded correction.
Its error is at most card(I)/B pointwise. -/
theorem average_corrections (a : Coefficients) (q H B : ℕ) (hH : 0 < H) (hB : 0 < B)
    (I : Finset ℕ) (hi : ∀ d ∈ I, 0 < d) (P : ℕ → ProgressionSum) (M : ℕ) {D : ℝ}
    (hlen : ∀ h ∈ range H, (P h).length ≤ M) (hsteps : ∀ h ∈ range H, ∀ u ∈ P h, u.progression.step ∈ I)
    (happ : ∀ h ∈ range H, coeffApprox (coeffDiff ((h:ℤ)*q) a) (P h) D) :
    ∃ (T : ProgressionSum) (r : ℤ → ℝ) (X : Finset ℤ),
      T.length ≤ 2*B*M ∧ (∀ u ∈ T, u.progression.step ∈ I) ∧
      (∀ F : Finset ℤ, (∑ x ∈ F, r x^2) ≤ D) ∧ (X.card:ℝ) ≤ 1024*D ∧
      (∀ x ∉ X, |r x| ≤ 1/32) ∧
      ∀ x, |(a x:ℝ)-latticeAverage a q H x-(value T x:ℝ)/B| ≤ |r x|+I.card/B := by
  classical
  let R := (range H).toList.flatMap P
  have hR : R.length ≤ H*M := by
    have h := sum_le_sum hlen
    simpa [R,List.length_flatMap,Function.comp_def] using h
  have hI (u : Term) (hu : u ∈ R) : u.progression.step ∈ I := by
    obtain ⟨h,hh,hu⟩ := List.mem_flatMap.mp hu; exact hsteps h (mem_toList.mp hh) u hu
  obtain ⟨W,hW,hstep,herr⟩ := rounded_progression_groups R I hi H B hH
  let T := I.toList.flatMap W
  let e (h : ℕ) := coeffDiff ((h:ℤ)*q) a - progressionCoeffs (P h)
  let E := ∑ h ∈ range H, e h
  let r (x : ℤ) := (E x:ℝ)/H
  let X := E.support.filter (fun x => 1/32 < |r x|)
  have re (x : ℤ) : r x = (∑ h ∈ range H, ((e h x:ℤ):ℝ))/H := by simp [r,E,Finsupp.finsetSum_apply]
  have energy (F : Finset ℤ) : (∑ x ∈ F, r x^2) ≤ D := by
    simp_rw [re]; apply averaged_residual_energy H hH
    intro i hi X; simpa only [e,Finsupp.sub_apply,progressionCoeffs_apply,Int.cast_sub] using happ i hi X
  refine ⟨T,r,X,?_,?_,energy,?_,?_,?_⟩
  · apply (Nat.mul_le_mul_left_iff hH).mp
    have hm := hW.trans (Nat.mul_le_mul_left (2*B) hR)
    simpa [T,List.length_flatMap,Function.comp_def,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hm
  · intro u hu; obtain ⟨d,hd,ht⟩ := List.mem_flatMap.mp hu; rw [hstep d (mem_toList.mp hd) u ht]; exact mem_toList.mp hd
  · have hp (x : ℤ) (hx : x ∈ X) : (1:ℝ)/1024 ≤ r x^2 := by
      have h := (mem_filter.mp hx).2
      change 1/32 < |r x| at h
      nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/32) h.le,sq_abs (r x)]
    have h := (sum_le_sum hp).trans (energy X)
    simp only [sum_const,nsmul_eq_mul] at h; linarith
  · intro x hx; by_contra! h
    have hn : x ∈ E.support := by
      by_contra h'; have hz : r x = 0 := by simp [r,Finsupp.not_mem_support_iff.mp h']
      rw [hz,abs_zero] at h; linarith
    exact hx (mem_filter.mpr ⟨hn,h⟩)
  · intro x
    have ER : (E x:ℤ) = (H:ℤ)*a x-latticeSum a q H x-value R x := by
      simp only [E,Finsupp.finsetSum_apply,e,Finsupp.sub_apply,progressionCoeffs_apply,coeffDiff_apply,difference,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,latticeSum,R,flatMap_value,sum_map_toList]
    have hT : value T x = ∑ d ∈ I,value (W d) x := by simp [T,flatMap_value]
    have hR := groupedCoeffs_sum R I hI x
    have hw := sum_le_sum (fun d (hd : d ∈ I) => (herr d hd x).le)
    have htot := (abs_sum_le_sum_abs _ I).trans hw
    simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← hT,hR] at htot
    have he : |(H:ℝ)*(value T x:ℝ)-(B:ℝ)*(value R x:ℝ)| ≤ I.card*H := by exact_mod_cast htot
    have hHp : (0:ℝ) < H := by exact_mod_cast hH
    have hBp : (0:ℝ) < B := by exact_mod_cast hB
    have hfrac : |(value R x:ℝ)/H-(value T x:ℝ)/B| ≤ (I.card:ℝ)/B := by
      apply le_of_mul_le_mul_right _ (mul_pos hHp hBp)
      rw [← abs_of_pos (mul_pos hHp hBp),← abs_mul]
      rw [show ((value R x:ℝ)/H-value T x/B)*(H*B) = -(H*value T x-B*value R x) by field_simp; ring,abs_neg,abs_of_pos (mul_pos hHp hBp)]
      calc
        _ ≤ (I.card:ℝ)*H := he
        _ = _ := by field_simp; ring
    have hr' : (a x:ℝ)-latticeAverage a q H x-(value R x:ℝ)/H = r x := by
      dsimp only [latticeAverage,r]; rw [ER]; push_cast; field_simp; ring
    have eq : (a x:ℝ)-latticeAverage a q H x-(value T x:ℝ)/B = r x+((value R x:ℝ)/H-(value T x:ℝ)/B) := by rw [← hr']; ring
    rw [eq]; exact (abs_add_le ..).trans (add_le_add_right hfrac _)

end Littlewood
