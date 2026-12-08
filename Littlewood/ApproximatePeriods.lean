module

public import Littlewood.LargePeriods

@[expose] public section

/-! Lemma 2.19 for an arbitrary set of good shifts. A density witness is
a finite subset with at least ct elements. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

def shiftEnergy (v : ℤ → ℤ) (U : Finset ℤ) (s : ℤ) : ℝ :=
  ∑ n ∈ U ∪ U.image (·+s), ((difference s v n:ℤ):ℝ)^2

theorem approximate_periods {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ (C K : ℝ) (k : ℕ), 0 < C ∧ 0 < K ∧ ∀ t : ℝ, 1 ≤ t → 2 ≤ c*t →
    ∀ (v : ℤ → ℤ) (U : Finset ℤ) (S : Set ℤ), (∀ j, j ∈ U ↔ v j ≠ 0) →
    (∃ S₀ : Finset ℤ, (S₀ : Set ℤ) ⊆ S ∧ c*t ≤ S₀.card) →
    (∀ s ∈ S, shiftEnergy v U s ≤ Λ*t) →
    (C*t < U.card → ∃ P : AP, S ⊆ (P.points : Set ℤ) ∧ (P.length:ℝ) ≤ K*t ∧
      ∀ z : ℤ, |(z:ℝ)| ≤ t → z*P.step ∈ k • (S-S)) ∧
    (∀ α : ℝ, (U.card:ℝ) ≤ α*t → (∑ j ∈ U, (v j:ℝ)^2) ≤ (2*(⌈4*α/c⌉₊:ℝ)^2*Λ)*t) := by
  classical
  obtain ⟨C,K,k,hC,hK,main⟩ := large_support_periods hc hΛ
  refine ⟨max C Λ,K,k,hC.trans_le (le_max_left ..),hK,?_⟩
  intro t ht hscale v U S hv hcard hper
  obtain ⟨S₀,h₀,hc₀⟩ := hcard
  have ht' := zero_lt_one.trans_le ht
  constructor
  · intro hm
    have hlarge := (mul_le_mul_of_nonneg_right (le_max_left C Λ) ht'.le).trans_lt hm
    have hbig := (mul_le_mul_of_nonneg_right (le_max_right C Λ) ht'.le).trans_lt hm
    have hs : S ⊆ ((U-U : Finset ℤ) : Set ℤ) := by
      intro s h
      have hmiss := (lostPoints_le_difference hv s).trans (hper s h)
      have hhit : (keptPoints U s).Nonempty := by
        have he := U.filter_card_add_filter_neg_card_eq_card (fun j => j-s ∈ U)
        change (keptPoints U s).card+(lostPoints U s).card = U.card at he
        by_contra hn; rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_add] at he
        rw [he] at hmiss; linarith
      obtain ⟨x,hx⟩ := hhit; obtain ⟨hx,hs'⟩ := mem_filter.mp hx
      exact mem_sub.mpr ⟨x,hx,x-s,hs',by abel⟩
    let F := ((U-U : Finset ℤ) : Set ℤ).toFinite.subset hs
    have hS : (F.toFinset : Set ℤ) = S := F.coe_toFinset
    have hN : c*t ≤ F.toFinset.card := hc₀.trans (by exact_mod_cast card_le_card (fun x hx => F.mem_toFinset.mpr (h₀ hx)))
    obtain ⟨P,hP,hL,hz⟩ := main t ht hscale v U F.toFinset hv hN hlarge (fun s h => hper s (F.mem_toFinset.mp h))
    refine ⟨P,fun x hx => hP (F.mem_toFinset.mpr hx),hL,?_⟩
    intro z h; have he := hz z h
    change z*P.step ∈ ((k • (F.toFinset-F.toFinset) : Finset ℤ) : Set ℤ) at he
    simpa [hS] using he
  · intro α hα; exact integer_small_support_shift_energy hc hΛ.le ht' hscale v U S₀
      (fun j hj => not_ne_iff.mp (fun h => hj ((hv j).mpr h))) hα hc₀ (fun s hs => hper s (h₀ hs))

end Littlewood
