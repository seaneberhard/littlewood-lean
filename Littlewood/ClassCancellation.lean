module

public import Littlewood.ClassOverlap

@[expose] public section

/-! The pairwise loss estimate used to add the localized lower bounds
from different classes in Proposition 2.27. -/
noncomputable section
open Finset MeasureTheory
namespace Littlewood

/-- Summing over ordered pairs with unequal indices counts each unordered
pair twice. No phase information is assumed. -/
theorem norm_sum_pair_loss {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℂ) :
    (∑ i ∈ S, ‖v i‖)-(∑ i ∈ S, ∑ j ∈ S.erase i, min ‖v i‖ ‖v j‖) ≤ ‖∑ i ∈ S, v i‖ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨k,hk,hm⟩ := S.exists_max_image (fun i => ‖v i‖) hne
  let rest := ∑ i ∈ S.erase k, ‖v i‖
  have row : (∑ j ∈ S.erase k, min ‖v k‖ ‖v j‖) = rest := sum_congr rfl
    (fun j hj => min_eq_right (hm j (mem_of_mem_erase hj)))
  have col (i) (hi : i ∈ S.erase k) : ‖v i‖ ≤ ∑ j ∈ S.erase i, min ‖v i‖ ‖v j‖ := by
    have hik := mem_erase.mp hi
    have h := single_le_sum (f := fun j => min ‖v i‖ ‖v j‖) (fun j _ => le_min (norm_nonneg _) (norm_nonneg _))
      (mem_erase.mpr ⟨hik.1.symm,hk⟩)
    exact (min_eq_left (hm i hik.2)).symm.le.trans h
  have hcol := sum_le_sum col
  have loss := add_le_add hcol row.ge
  rw [sum_erase_add _ _ hk] at loss
  have total := sum_erase_add S v hk
  have htri : ‖v k‖ ≤ ‖∑ i ∈ S, v i‖ + rest := by
    rw [← total]
    have h := norm_sub_le ((∑ i ∈ S.erase k, v i)+v k) (∑ i ∈ S.erase k, v i)
    rw [add_sub_cancel_left] at h
    exact h.trans (add_le_add_right (norm_sum_le _ _) _)
  have masses := sum_erase_add S (fun i => ‖v i‖) hk
  change rest+‖v k‖ = _ at masses
  change rest+rest ≤ _ at loss
  linarith

/-- Each class can use its own subwindow of V. The integral loss is
controlled by the actual pair overlaps on V. -/
theorem add_class_windows {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → Torus → ℂ) (hF : ∀ i, Continuous (F i))
    (V : Set Torus) (U : ι → Set Torus) (hU : ∀ i ∈ S, U i ⊆ V) :
    (∑ i ∈ S, ∫ x in U i, ‖F i x‖ ∂torusHaar) -
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∫ x in V, min ‖F i x‖ ‖F j x‖ ∂torusHaar) ≤
      ∫ x in V, ‖∑ i ∈ S, F i x‖ ∂torusHaar := by
  have hi (i) : IntegrableOn (fun x => ‖F i x‖) V torusHaar :=
    ((hF i).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hp (i j) : IntegrableOn (fun x => min ‖F i x‖ ‖F j x‖) V torusHaar :=
    (((hF i).norm.min (hF j).norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have all : IntegrableOn (fun x => ‖∑ i ∈ S, F i x‖) V torusHaar :=
    ((continuous_finsetSum _ (fun i _ => hF i)).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hh := integral_mono ((integrable_finsetSum _ (fun i _ => hi i)).sub
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j)))) all (fun x => norm_sum_pair_loss S (fun i => F i x))
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hi i)) (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j))),
    integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j))] at hh
  simp_rw [integral_finsetSum _ (fun j _ => hp _ j)] at hh
  exact (sub_le_sub_right (sum_le_sum (fun i hi' => setIntegral_mono_set (hi i) (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ (hU i hi')))) _).trans hh

end Littlewood
