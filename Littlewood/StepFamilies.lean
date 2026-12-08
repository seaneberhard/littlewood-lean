module

public import Littlewood.BooleanProgressions

@[expose] public section

/-! The possible differences in the deterministic induction are lcms of
nonempty subsets of the input directions, even when directions repeat. -/
noncomputable section
open Finset
namespace Littlewood

def lcmFamily (D : Finset ℕ) := (D.powerset.filter Finset.Nonempty).image (fun S => S.lcm id)

theorem mem_lcmFamily {d : ℕ} {D : Finset ℕ} :
    d ∈ lcmFamily D ↔ ∃ S ⊆ D, S.Nonempty ∧ S.lcm id = d := by simp [lcmFamily,and_assoc]

theorem card_lcmFamily (D : Finset ℕ) : (lcmFamily D).card ≤ 2^D.card :=
  card_image_le.trans ((card_filter_le ..).trans_eq (card_powerset _))

theorem mem_own_lcmFamily {d : ℕ} {D : Finset ℕ} (hd : d ∈ D) : d ∈ lcmFamily D :=
  mem_lcmFamily.mpr ⟨{d},singleton_subset_iff.mpr hd,singleton_nonempty _,by simp⟩

theorem lcmFamily_mono {D E : Finset ℕ} (hs : D ⊆ E) : lcmFamily D ⊆ lcmFamily E := by
  intro d h; obtain ⟨S,hS,hn,he⟩ := mem_lcmFamily.mp h; exact mem_lcmFamily.mpr ⟨S,hS.trans hs,hn,he⟩

theorem lcmFamily_lower {D : Finset ℕ} {q d : ℕ} (hq : 0 < q) (hD : ∀ s ∈ D, q ≤ s) (hd : d ∈ lcmFamily D) : q ≤ d := by
  obtain ⟨E,hE,⟨s,hs⟩,rfl⟩ := mem_lcmFamily.mp hd
  have hp : 0 < E.lcm id := by apply Nat.pos_of_ne_zero; intro h; obtain ⟨i,hi,hz⟩ := lcm_eq_zero_iff.mp h; have := hD i (hE hi); dsimp at hz; omega
  exact (hD s (hE hs)).trans (Nat.le_of_dvd hp (dvd_lcm (f := id) hs))

theorem lcmFamily_closed {ι : Type*} [DecidableEq ι] (E : Finset ι) (step : ι → ℕ) (D : Finset ℕ)
    (hs : ∀ i ∈ E, step i ∈ lcmFamily D) (hn : E.Nonempty) : E.lcm step ∈ lcmFamily D := by
  classical
  choose S hS using fun i : {i // i ∈ E} => mem_lcmFamily.mp (hs i i.property)
  let U := E.attach.biUnion S
  have hU : U ⊆ D := by intro u hu; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu; exact (hS i).1 hi
  have he (i : {i // i ∈ E}) : (S i).lcm id = step i := (hS i).2.2
  obtain ⟨i,hi⟩ := hn
  obtain ⟨s,hs⟩ := (hS ⟨i,hi⟩).2.1
  refine mem_lcmFamily.mpr ⟨U,hU,⟨s,mem_biUnion.mpr ⟨⟨i,hi⟩,mem_attach ..,hs⟩⟩,Nat.dvd_antisymm ?_ ?_⟩
  · apply Finset.lcm_dvd; intro s hs; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    exact (dvd_lcm (f := id) hi).trans (he i ▸ dvd_lcm i.property)
  · apply Finset.lcm_dvd; intro j hj; rw [← he ⟨j,hj⟩]
    apply Finset.lcm_dvd; intro s hs; exact dvd_lcm (f := id) (mem_biUnion.mpr ⟨⟨j,hj⟩,mem_attach ..,hs⟩)

end Littlewood
