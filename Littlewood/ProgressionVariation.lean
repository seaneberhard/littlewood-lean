module

public import Littlewood.QuantizedVariation

@[expose] public section

/-! Group the terms approximating the differences by their progression
step and round their actual average in the proof of Lemma 2.20. -/
noncomputable section
open Finset
namespace Littlewood

theorem coeffVariation_partial (a : Coefficients) (X : Finset ℤ) :
    (∑ x ∈ X, (a x).natAbs) ≤ coeffVariation a := by
  have e := sum_subset (f := fun x => (a x).natAbs) (subset_union_left (s₁ := a.support) (s₂ := X))
    (fun _ _ h => by simp [Finsupp.not_mem_support_iff.mp h])
  exact (sum_le_sum_of_subset (subset_union_right (s₁ := a.support) (s₂ := X))).trans_eq e.symm

theorem coeffVariation_add_le (a b : Coefficients) :
    coeffVariation (a+b) ≤ coeffVariation a+coeffVariation b := by
  let X := (a+b).support
  have h (x : ℤ) : ((a+b) x).natAbs ≤ (a x).natAbs+(b x).natAbs := Int.natAbs_add_le ..
  exact (sum_le_sum (s := X) (fun x _ => h x)).trans (by
    rw [sum_add_distrib]; exact Nat.add_le_add (coeffVariation_partial a _) (coeffVariation_partial b _))

theorem coeffDiff_add (s : ℤ) (a b : Coefficients) : coeffDiff s (a+b) = coeffDiff s a + coeffDiff s b := by
  ext x; simp [difference]; abel

def termCoeffs (p : Term) : Coefficients := Finsupp.onFinset p.progression.points p.value (by
  intro x hx; by_contra hn; exact hx (by simp [Term.value,indicator,hn]))

private theorem boundaryLeft (p : AP) (x : ℤ) (hin : x ∈ p.points) (hout : x-p.step ∉ p.points) : x = p.first := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hin
  cases i with
  | zero => simp
  | succ j =>
    exfalso; apply hout; apply mem_image.mpr
    exact ⟨j,mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hi)),by push_cast; ring⟩

private theorem boundaryRight (p : AP) (x : ℤ) (hin : x-p.step ∈ p.points) (hout : x ∉ p.points) : x = p.stop := by
  obtain ⟨i,hi,hx⟩ := mem_image.mp hin
  have h : x = p.first+((i+1:ℕ):ℤ)*p.step := by push_cast; linarith only [hx]
  by_cases hlen : i+1 < p.length
  · exact False.elim (hout (mem_image.mpr ⟨i+1,mem_range.mpr hlen,h.symm⟩))
  · have he : i+1 = p.length := by have := mem_range.mp hi; omega
    simpa only [he,AP.stop] using h

theorem term_lattice_variation (p : Term) :
    coeffVariation (coeffDiff p.progression.step (termCoeffs p)) ≤ 2 := by
  let d := coeffDiff p.progression.step (termCoeffs p)
  let X : Finset ℤ := {p.progression.first,p.progression.stop}
  have sub : d.support ⊆ X := by
    intro x hx
    have hn := Finsupp.mem_support_iff.mp hx
    by_cases h : x ∈ p.progression.points <;> by_cases h' : x-p.progression.step ∈ p.progression.points
    · exact False.elim (hn (by simp [d,termCoeffs,difference,Term.value,indicator,h,h']))
    · simp [X,boundaryLeft _ _ h h']
    · simp [X,boundaryRight _ _ h' h]
    · exact False.elim (hn (by simp [d,termCoeffs,difference,Term.value,indicator,h,h']))
  have bound (x : ℤ) : (d x).natAbs ≤ 1 := by
    rcases p with ⟨b,r⟩
    cases b <;> by_cases h : x ∈ r.points <;> by_cases h' : x-r.step ∈ r.points <;> simp [d,termCoeffs,difference,Term.value,indicator,h,h']
  have H := sum_le_sum (s := d.support) (fun x _ => bound x)
  simp only [sum_const,nsmul_eq_mul,mul_one] at H
  exact H.trans ((card_le_card sub).trans (card_insert_le .. |>.trans (by simp)))

def groupedCoeffs (d : ℕ) : ProgressionSum → Coefficients
  | [] => 0
  | p::P => (if p.progression.step = d then termCoeffs p else 0) + groupedCoeffs d P

theorem groupedCoeffs_sum (P : ProgressionSum) (I : Finset ℕ) (hI : ∀ p ∈ P, p.progression.step ∈ I) (x : ℤ) :
    (∑ d ∈ I, groupedCoeffs d P x) = value P x := by
  induction P with
  | nil => simp [groupedCoeffs,value]
  | cons p P ih =>
    have hp := hI p (by simp)
    have hP := ih (fun t ht => hI t (by simp [ht]))
    have point (d : ℕ) : groupedCoeffs d (p::P) x = (if d = p.progression.step then p.value x else 0)+groupedCoeffs d P x := by
      by_cases h : d = p.progression.step <;> simp [groupedCoeffs,termCoeffs,h,eq_comm]
    simp only [point,sum_add_distrib,hP]; simp [hp,value]

theorem grouped_variation_bound (P : ProgressionSum) (I : Finset ℕ) :
    (∑ d ∈ I, coeffVariation (coeffDiff d (groupedCoeffs d P))) ≤ 2*P.length := by
  induction P with
  | nil =>
    have he (s : ℤ) : coeffDiff s 0 = 0 := by ext; simp [difference]
    simp [groupedCoeffs,he,coeffVariation]
  | cons p P ih =>
    have h (d : ℕ) : coeffVariation (coeffDiff d (groupedCoeffs d (p::P))) ≤
        (if d = p.progression.step then 2 else 0)+coeffVariation (coeffDiff d (groupedCoeffs d P)) := by
      by_cases hd : d = p.progression.step
      · subst d; simp only [groupedCoeffs,if_pos rfl,coeffDiff_add]
        exact (coeffVariation_add_le ..).trans (Nat.add_le_add_right (term_lattice_variation p) _)
      · simp [groupedCoeffs,hd,Ne.symm hd]
    have H := sum_le_sum (s := I) (fun d _ => h d)
    rw [sum_add_distrib] at H
    simpa only [List.length_cons,Nat.mul_succ] using H.trans (by
      have he : (∑ d ∈ I, if d = p.progression.step then 2 else 0) ≤ 2 := by simp; split <;> omega
      omega)

theorem rounded_progression_groups (P : ProgressionSum) (I : Finset ℕ) (hI : ∀ d ∈ I, 0 < d)
    (H B : ℕ) (hH : 0 < H) :
    ∃ T : ℕ → ProgressionSum,
      H*(∑ d ∈ I, (T d).length) ≤ 2*B*P.length ∧
      (∀ d ∈ I, ∀ p ∈ T d, p.progression.step = d) ∧
      ∀ d ∈ I, ∀ x, |(H:ℤ)*value (T d) x-(B:ℤ)*groupedCoeffs d P x| < H := by
  let a (d : ℕ) := B • groupedCoeffs d P
  obtain ⟨T,hT,step,err⟩ := simultaneous_quantization I a id hI hH
  refine ⟨T,?_,step,?_⟩
  · have hs (d : ℕ) : coeffDiff d (a d) = B • coeffDiff d (groupedCoeffs d P) := by
      ext; simp [a,difference,nsmul_eq_mul]; ring
    have hv (v : Coefficients) : coeffVariation (B • v) ≤ B*coeffVariation v := by
      let X := (B • v).support
      have H' := Nat.mul_le_mul_left B (coeffVariation_partial v X)
      change ∑ x ∈ X, _ ≤ _; rw [mul_sum] at H'
      simpa [Finsupp.smul_apply,nsmul_eq_mul,Int.natAbs_mul] using H'
    simp only [id_eq,hs] at hT
    have hv' := sum_le_sum (s := I) (fun d _ => hv (coeffDiff d (groupedCoeffs d P)))
    rw [← mul_sum] at hv'
    exact (hT.trans hv').trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left B (grouped_variation_bound P I))
  · intro d hd x; simpa [a,nsmul_eq_mul] using err d hd x

end Littlewood
