module

public import Littlewood.PeriodQuotient

@[expose] public section

/-! Normalize a finite set of integer periods by its minimum and its
difference lattice, before passing to the cyclic group of its diameter. -/
noncomputable section
open Finset AddSubgroup
open scoped Pointwise
namespace Littlewood

theorem normalize_periods (S : Finset ℤ) (hs : 1 < S.card) :
    ∃ (a : ℤ) (l M : ℕ) (E : Finset ℤ), 0 < l ∧ 0 < M ∧ 0 ∈ E ∧ (M:ℤ) ∈ E ∧
      E ⊆ Icc 0 (M:ℤ) ∧ S = E.image (fun e => a+e*l) ∧ E.card = S.card ∧
      AddSubgroup.closure ((reducePeriods M E : Finset (ZMod M)) : Set (ZMod M)) = ⊤ := by
  classical
  have hS : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hS
  let W := S.image (fun s => s-a)
  let H := AddSubgroup.closure (W : Set ℤ)
  obtain ⟨d,hd⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp H.isAddCyclic
  let l := d.natAbs
  have hH : zmultiples (l:ℤ) = H := (Int.zmultiples_natAbs d).trans hd
  have hdvd (w : ℤ) (hw : w ∈ W) : (l:ℤ) ∣ w := Int.mem_zmultiples_iff.mp (hH.symm ▸ (AddSubgroup.subset_closure hw : w ∈ H))
  have hl : 0 < l := by
    obtain ⟨s,hs',hne⟩ := exists_ne_of_one_lt_card hs a
    have hv := hdvd (s-a) (mem_image_of_mem _ hs')
    by_contra! h; have : l = 0 := Nat.eq_zero_of_le_zero h
    simp [this,sub_ne_zero.mpr hne] at hv
  let E := W.image (fun w => w/(l:ℤ))
  have hE (s : ℤ) (hs' : s ∈ S) : (s-a)/(l:ℤ) ∈ E := mem_image_of_mem _ (mem_image_of_mem _ hs')
  have hlz : 0 < (l:ℤ) := by exact_mod_cast hl
  have h0 : 0 ∈ E := by simpa only [sub_self,Int.zero_ediv] using hE a (min'_mem ..)
  have enonneg (e : ℤ) (he : e ∈ E) : 0 ≤ e := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he; obtain ⟨s,hs',rfl⟩ := mem_image.mp hw
    exact Int.ediv_nonneg (sub_nonneg.mpr (min'_le _ _ hs')) hlz.le
  have hrepr : S = E.image (fun e : ℤ => a+e*l) := by
    ext s; constructor
    · intro h; exact mem_image.mpr ⟨_,hE s h,by rw [Int.ediv_mul_cancel (hdvd _ (mem_image_of_mem _ h))]; abel⟩
    · intro h; obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he; rw [Int.ediv_mul_cancel (hdvd w hw)]
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hw; simpa using hs'
  have hcard : E.card = S.card := by
    rw [hrepr,card_image_of_injective _ (fun i j h => mul_right_cancel₀ hlz.ne' (add_left_cancel h))]
  let m := E.max' ⟨0,h0⟩
  have hm : 0 < m := by
    obtain ⟨e,he,hne⟩ := exists_ne_of_one_lt_card (hcard.symm ▸ hs) (0:ℤ)
    exact (lt_of_le_of_ne (enonneg e he) hne.symm).trans_le (le_max' _ _ he)
  let M := m.toNat
  have hMz : (M:ℤ) = m := Int.toNat_of_nonneg hm.le
  have hM : 0 < M := by omega
  have inorm : AddSubgroup.closure (E : Set ℤ) = ⊤ := by
    let φ : ℤ →+ ℤ := AddMonoidHom.mulRight (l:ℤ)
    have sub : H ≤ (AddSubgroup.closure (E : Set ℤ)).map φ := by
      apply (AddSubgroup.closure_le _).mpr
      intro w hw; refine ⟨w/l,AddSubgroup.subset_closure (mem_image_of_mem _ hw),?_⟩
      exact Int.ediv_mul_cancel (hdvd _ hw)
    have hin : (l:ℤ) ∈ H := hH ▸ mem_zmultiples _
    obtain ⟨e,he,hv⟩ := sub hin
    change e*(l:ℤ) = (l:ℤ) at hv
    have : e = 1 := mul_right_cancel₀ hlz.ne' (hv.trans (one_mul _).symm)
    apply top_unique; rw [← AddSubgroup.closure_singleton_int_one_eq_top]
    exact (AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr (this ▸ he))
  refine ⟨a,l,M,E,hl,hM,h0,hMz.symm ▸ E.max'_mem _,fun e he => mem_Icc.mpr ⟨enonneg e he,hMz.symm ▸ le_max' _ _ he⟩,hrepr,hcard,?_⟩
  rw [reducePeriods,Finset.coe_image,← AddMonoidHom.map_closure,inorm]
  exact AddSubgroup.map_top_of_surjective _ ZMod.intCast_surjective

theorem reduced_period_count {M : ℕ} {E : Finset ℤ} (hE : E ⊆ Icc 0 (M:ℤ)) :
    E.card ≤ (reducePeriods M E).card+1 := by
  let F := E.erase (M:ℤ)
  have hin (x : ℤ) (hx : x ∈ F) : 0 ≤ x ∧ x < M := by
    have h := mem_Icc.mp (hE (mem_of_mem_erase hx)); exact ⟨h.1,lt_of_le_of_ne h.2 (ne_of_mem_erase hx)⟩
  have inj : ((F : Finset ℤ) : Set ℤ).InjOn (fun x : ℤ => (x:ZMod M)) := by
    intro x hx y hy he
    have h := (ZMod.intCast_eq_intCast_iff' x y M).mp he
    simpa only [Int.emod_eq_of_lt (hin x hx).1 (hin x hx).2,Int.emod_eq_of_lt (hin y hy).1 (hin y hy).2] using h
  have hcard : F.card ≤ (reducePeriods M E).card :=
    card_le_card_of_injOn (fun x : ℤ => (x:ZMod M)) (fun x hx => mem_image_of_mem _ (mem_of_mem_erase hx)) inj
  have hle : E.card ≤ F.card+1 := by
    by_cases h : (M:ℤ) ∈ E
    · simp [F,card_erase_of_mem h]; have := card_pos.mpr ⟨_,h⟩; omega
    · simp [F,h]
  omega

end Littlewood
