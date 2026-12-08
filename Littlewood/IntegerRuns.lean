module

public import Littlewood.BoundaryRuns
public import Littlewood.CoefficientDifferences

@[expose] public section

/-! Exact progression representation of any integer sequence from its
total variation on a fixed lattice. -/
noncomputable section
open Finset
namespace Littlewood

def coeffVariation (a : Coefficients) : ℕ := ∑ x ∈ a.support, (a x).natAbs

theorem coeffEnergy_partial (a : Coefficients) (X : Finset ℤ) :
    (∑ x ∈ X, (a x:ℝ)^2) ≤ coeffEnergy a := by
  have eq := sum_subset (f := fun x => (a x:ℝ)^2) (subset_union_left (s₁ := a.support) (s₂ := X))
    (fun i _ h => by simp [Finsupp.not_mem_support_iff.mp h])
  exact (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := a.support) (s₂ := X)) (fun _ _ _ => sq_nonneg _)).trans_eq eq.symm

theorem integer_run_representation (a : Coefficients) (q : ℕ) (hq : 0 < q) :
    ∃ P : ProgressionSum, P.length = coeffVariation (coeffDiff q a) ∧
      (∀ p ∈ P, p.progression.step = q) ∧ ∀ x, value P x = a x := by
  classical
  let d := coeffDiff q a
  let N := (a.support ∪ {0}).max' ⟨0,by simp⟩+1
  let ray (y : ℤ) := AP.segment q hq y y N
  let pieces (y : ℤ) : ProgressionSum := List.replicate (d y).natAbs ⟨decide (0 ≤ d y),ray y⟩
  let P := d.support.toList.flatMap pieces
  refine ⟨P,?_,?_,?_⟩
  · simp [P,pieces,List.length_flatMap,coeffVariation,d,Function.comp_def]
  · intro p hp; obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hp
    rw [(List.mem_replicate.mp hy).2]; exact AP.segment_step q hq y y N
  intro x
  let f (y : ℤ) := indicator (ray y).points x
  have single (y : ℤ) : value (pieces y) x = d y*f y := by
    by_cases h : 0 ≤ d y
    · simp [value,pieces,Term.value,h,f,Int.natCast_natAbs,abs_of_nonneg h,nsmul_eq_mul]
    · simp [value,pieces,Term.value,h,f,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),nsmul_eq_mul]
  have join (l : List ℤ) : value (l.flatMap pieces) x = (l.map (fun y => d y*f y)).sum := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons,show value (pieces y ++ l.flatMap pieces) x = value (pieces y) x + value (l.flatMap pieces) x by simp [value],single,ih]; rfl
  change value (d.support.toList.flatMap pieces) x = _
  rw [join]; simp only [sum_map_toList]
  let T := shiftSet a.support q
  let X := a.support ∪ T
  have sub : d.support ⊆ X := by
    intro y hy; apply Classical.byContradiction; intro hout
    obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬ (y ∈ a.support ∨ y ∈ T) from fun h => hout (mem_union.mpr h))
    have ho : y-(q:ℤ) ∉ a.support := fun h => h₂ ((mem_shiftSet ..).mpr h)
    apply Finsupp.mem_support_iff.mp hy
    simp [d,difference,Finsupp.not_mem_support_iff.mp h₁,Finsupp.not_mem_support_iff.mp ho]
  rw [sum_subset (f := fun y => d y*f y) sub (fun _ _ hn => by simp [Finsupp.not_mem_support_iff.mp hn])]
  have e₁ := sum_subset (f := fun y => a y*f y) (show a.support ⊆ X from subset_union_left)
    (fun _ _ hn => by simp [Finsupp.not_mem_support_iff.mp hn])
  have e₂ := sum_subset (f := fun y => a (y-q)*f y) (show T ⊆ X from subset_union_right)
    (fun y _ hn => by simp [Finsupp.not_mem_support_iff.mp (fun hh => hn ((mem_shiftSet ..).mpr hh))])
  have e₃ : (∑ y ∈ T, a (y-q)*f y) = ∑ y ∈ a.support, a y*f (y+q) := by
    dsimp only [T,shiftSet]; rw [sum_image (fun _ _ _ _ hh => add_right_cancel hh)]; simp
  simp only [d,coeffDiff_apply,difference,sub_mul,sum_sub_distrib]
  rw [← e₁,← e₂,e₃,← sum_sub_distrib]
  by_cases hx : x < N
  · have e (y : ℤ) : f y - f (y+q) = if x = y then 1 else 0 := by
      simpa only [f,ray,indicator,AP.mem_segment,hx,true_and] using lattice_ray_step hq x y
    simp_rw [← mul_sub,e,mul_ite,mul_one,mul_zero]; simp; exact Eq.symm
  · have h (y : ℤ) : f y = 0 := by simp [f,ray,indicator,AP.mem_segment,hx]
    have hz : x ∉ a.support := by
      intro ha; have he := le_max' (a.support ∪ {0}) x (mem_union_left _ ha)
      dsimp [N] at hx; omega
    simp [h,Finsupp.not_mem_support_iff.mp hz]

end Littlewood
