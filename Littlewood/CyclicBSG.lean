module

public import Littlewood.GridTransference
public import AddCombi.BSG
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section

/-! High-energy sets of cell indices contain a large subset with small
doubling. Apply the Balog–Szemerédi–Gowers theorem from AddCombi. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

/-- The cardinality form of AddCombi's density-normalized BSG theorem. -/
private theorem bsg_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {K : ℝ} (hK : 0 ≤ K) (hA : A.Nonempty)
    (hE : K⁻¹ * (A.card : ℝ)^3 ≤ (A.addEnergy A : ℝ)) :
    ∃ B ⊆ A, (2^4 : ℝ)⁻¹ * K⁻¹ * A.card ≤ B.card ∧
      ((B-B).card : ℝ) ≤ 2^14 * K^6 * B.card := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have dens (S : Finset G) : (S.dens : ℝ) = S.card / (Fintype.card G : ℝ) := by
    simp [Finset.dens]
  have energy : (A.addEnergy' A : ℝ) = (A.addEnergy A : ℝ) / (Fintype.card G : ℝ)^3 := by
    simp [Finset.addEnergy', Finset.addEnergy, pow_succ, NNRat.cast_mul]
  have h : K⁻¹ * (A.dens : ℝ)^3 ≤ (A.addEnergy' A : ℝ) := by
    simpa only [dens, energy, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hn 3)]
      using hE
  obtain ⟨B, hB, hlo, hhi⟩ := BSG_self' hK hA h
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [dens, ← mul_div_assoc, div_le_div_iff_of_pos_right hn] using hlo
  · simpa only [dens, ← mul_div_assoc, div_le_div_iff_of_pos_right hn] using hhi

private theorem pairCount_eq {q : ℕ} (W : Finset (ZMod q)) (k : ZMod q) :
    (pairStarts W k).card = ((W ×ˢ W).filter fun p => p.1+p.2 = k).card := by
  apply Finset.card_nbij' (fun i => (i,k-i)) Prod.fst
  · intro i hi
    obtain ⟨hi,hki⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hki⟩,add_sub_cancel i k⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨hij,hs⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    apply mem_filter.mpr
    exact ⟨hi,by simpa only [← hs,add_sub_cancel_left] using hj⟩
  · intro i _; rfl
  · rintro ⟨i,j⟩ h
    have he := (mem_filter.mp h).2
    exact Prod.ext rfl (by dsimp at he ⊢; rw [← he]; abel)

theorem cyclicEnergy_eq_addEnergy {q : ℕ} [NeZero q] (W : Finset (ZMod q)) :
    cyclicEnergy W = (W.addEnergy W:ℝ) := by
  rw [Finset.addEnergy_eq_sum_sq]
  simp only [cyclicEnergy,pairCount,pairCount_eq,Nat.cast_sum,Nat.cast_pow]

theorem cyclicEnergy_le_cube {q : ℕ} [NeZero q] (W : Finset (ZMod q)) :
    cyclicEnergy W ≤ (W.card:ℝ)^3 := by
  have hsum : ∑ k : ZMod q, pairCount W k = (W.card:ℝ)^2 := by
    simp only [pairCount,pairCount_eq,← Nat.cast_sum]
    rw [sum_card_fiberwise_eq_card_filter]
    simp [sq]
  have hr k : pairCount W k ≤ W.card := by
    unfold pairCount pairStarts; exact_mod_cast (card_le_card (filter_subset (fun j => k-j ∈ W) W))
  calc
    _ ≤ ∑ k : ZMod q, W.card * pairCount W k := sum_le_sum fun k _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hr k) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum,hsum]; ring

/-- Constants in this statement are uniform in the prime, the scale and W.
The parameter z will be q/t. -/
theorem cyclic_bsg_extract {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (q : ℕ) (hp : q.Prime) (W : Finset (ZMod q)) (z : ℝ),
      0 < z → (W.card:ℝ) ≤ Λ*z → a*z^3 ≤ @cyclicEnergy q ⟨hp.ne_zero⟩ W →
      ∃ X ⊆ W, c*z ≤ X.card ∧ ((X+X).card:ℝ) ≤ K*X.card := by
  let k := Λ^3/a
  have hk : 0 < k := by dsimp [k]; positivity
  let d := (2:ℝ)^14*k^6
  have hd : 0 < d := by positivity
  refine ⟨(1/16)*k⁻¹*(a/Λ^2), d^2,by positivity,by positivity,?_⟩
  intro q hp W z hz hsize hE
  haveI : NeZero q := ⟨hp.ne_zero⟩
  have hw : W.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h,cyclicEnergy_eq_addEnergy] at hE
    exact (not_le_of_gt (mul_pos ha (pow_pos hz 3))) hE
  have hlow : (a/Λ^2)*z ≤ W.card := by
    have h := hE.trans (cyclicEnergy_le_cube W)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg W.card) hsize 2) (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)
    apply (le_of_mul_le_mul_right (a := z^2) _ (sq_pos_of_pos hz))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hΛ)]
    nlinarith only [h,h₂]
  have hbal : k⁻¹*(W.card:ℝ)^3 ≤ (W.addEnergy W:ℝ) := by
    rw [← cyclicEnergy_eq_addEnergy]
    apply le_trans _ hE
    calc
      _ ≤ k⁻¹*(Λ*z)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3) (inv_nonneg.mpr hk.le)
      _ = _ := by dsimp [k]; field_simp
  obtain ⟨X,hX,hlarge,hdiff⟩ := bsg_card hk.le hw hbal
  have hlarge' : (1/16)*k⁻¹*(a/Λ^2)*z ≤ X.card := by
    calc
      _ = (1/16)*k⁻¹*((a/Λ^2)*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ _ := by norm_num at hlarge ⊢; exact hlarge
  have hcard : 0 < (X.card:ℝ) := (by positivity : 0 < (1/16)*k⁻¹*(a/Λ^2)*z).trans_le hlarge'
  have htri : ((X+X).card:ℝ)*X.card ≤ ((X-X).card:ℝ)*(X-X).card := by
    exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub X X X
  have hdiff' : ((X-X).card:ℝ) ≤ d*X.card := hdiff
  have h' := htri.trans (mul_self_le_mul_self (Nat.cast_nonneg _) hdiff')
  refine ⟨X,hX,hlarge',le_of_mul_le_mul_right ?_ hcard⟩
  calc
    _ ≤ _ := h'
    _ = _ := by ring

end Littlewood
