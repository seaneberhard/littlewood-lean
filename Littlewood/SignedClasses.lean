module

public import Littlewood.PartitionShifts

@[expose] public section

/-! Exact expansion of the difference multiplier on the light
components, keeping the signs needed for the half-line fit. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

theorem multiplier_subset_sum {p : ℕ} (h : Fin p → ℤ) (x : Torus) :
    multiplier (List.ofFn h) x = ∑ T : Finset (Fin p), (-1:ℂ)^T.card * fourier (∑ i ∈ T, h i) x := by
  classical
  have prod (T : Finset (Fin p)) : (∏ i ∈ T, fourier (h i) x) = fourier (∑ i ∈ T, h i) x := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih => rw [prod_insert hi,sum_insert hi,fourier_add,ih]
  rw [multiplier_ofFn]
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  simp only [powerset_univ,Finset.prod_neg,prod]

namespace ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

def signedPiece {p : ℕ} (n : ℕ) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (x : Torus) :=
  (-1:ℂ)^a.2.card * (fourier (∑ i ∈ a.2, h i) x * D.piece n a.1 x)

theorem signed_L2 {p : ℕ} (n) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) :
    MemLp (D.signedPiece n a h) 2 torusHaar := (memLp_modulate (D.piece_L2 n a.1) _).const_mul _

@[simp] theorem norm_signedPiece {p : ℕ} (n) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (x) :
    ‖D.signedPiece n a h x‖ = ‖D.piece n a.1 x‖ := by simp [signedPiece,norm_character]

theorem signed_support {p : ℕ} (n) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) :
    Function.support (D.signedPiece n a h) ⊆ (D.P n a.1).carrier := by
  intro x hx; exact D.piece_support n a.1 (fun hz => hx (by simp [signedPiece,hz]))

theorem signed_coeff {p : ℕ} (n) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (j : ℤ) :
    fourierCoeff (D.signedPiece n a h) j = (-1:ℂ)^a.2.card * D.lightVector n a h j := by
  change fourierCoeff (fun x => (-1:ℂ)^a.2.card * (fourier (∑ i ∈ a.2, h i) x * D.piece n a.1 x)) j = _
  rw [fourierCoeff.const_mul]
  simp only [lightVector,subsetVector,shiftedVector,fourierVector_apply]

def lightLabels := Finset.univ.filter (fun i : Fin D.k => D.c i = i ∧ i ∉ D.heavy)

theorem indices_eq_product (p : ℕ) : D.lightIndices p = D.lightLabels ×ˢ (univ : Finset (Finset (Fin p))) := by
  ext ⟨i,T⟩; simp [lightIndices,lightLabels]

theorem sum_heavyIndex {G : Type*} [AddCommMonoid G] (f : Fin D.k → G) :
    (∑ i, f (D.heavyIndex i)) = ∑ i ∈ D.heavy, f i := by
  have he := congrArg (fun S : Finset (Fin D.k) => ∑ i ∈ S, f i) (D.heavy.map_orderEmbOfFin_univ rfl)
  simpa only [sum_map,heavyIndex,RelEmbedding.coe_toEmbedding] using he

theorem signed_expansion {p : ℕ} (n) (h : Fin p → ℤ) (x : Torus) :
    (∑ a ∈ D.lightIndices p, D.signedPiece n a h x) +
      dampedRemainder (List.ofFn (D.Q n)) (D.Y n) (List.ofFn h) x +
      (∑ i : Fin D.heavy.card, multiplier (List.ofFn h) x*D.piece n (D.heavyIndex i) x) =
      multiplier (List.ofFn h) x * D.Y n x := by
  classical
  let W := multiplier (List.ofFn h) x
  have one (i : Fin D.k) : (∑ T : Finset (Fin p), D.signedPiece n (i,T) h x) = W * D.piece n i x := by
    dsimp only [W]; rw [multiplier_subset_sum,sum_mul]
    exact sum_congr rfl (fun T _ => by dsimp [signedPiece]; ring)
  rw [D.indices_eq_product,sum_product]
  simp_rw [one]
  rw [D.sum_heavyIndex (fun i => multiplier (List.ofFn h) x*D.piece n i x)]
  have zero (i : Fin D.k) (hne : D.c i ≠ i) : D.piece n i x = 0 := by
    apply Set.indicator_of_notMem
    intro hx
    obtain ⟨j,he,_⟩ := Set.mem_iUnion₂.mp hx
    exact hne (he ▸ D.idempotent j)
  have split : (∑ i ∈ D.lightLabels, W*D.piece n i x)+(∑ i ∈ D.heavy, W*D.piece n i x) =
      ∑ i, W*D.piece n i x := by
    rw [← sum_union (show Disjoint D.lightLabels D.heavy from Finset.disjoint_left.mpr (fun i hi hH => (mem_filter.mp hi).2.2 hH))]
    apply sum_subset (subset_univ _); intro i _ hh
    have hH : i ∉ D.heavy := fun h => hh (mem_union_right _ h)
    have hfix : D.c i ≠ i := fun h => hh (mem_union_left _ (mem_filter.mpr ⟨mem_univ i,h,hH⟩))
    simp [zero i hfix]
  have hsum := classPiece_split id rfl (D.Q n) D.c (D.Y n) x
  change (∑ i, D.piece n i x)+remainder _ (D.Y n) x = D.Y n x at hsum
  calc
    _ = ((∑ i ∈ D.lightLabels, W*D.piece n i x)+(∑ i ∈ D.heavy, W*D.piece n i x))+W*remainder _ (D.Y n) x := by unfold dampedRemainder; dsimp [W]; ring
    _ = _ := by rw [split,← mul_sum,← mul_add,hsum]

theorem signed_mass_sum {p : ℕ} (n) (h : Fin p → ℤ) :
    (∑ a ∈ D.lightIndices p, ∫ x, ‖D.signedPiece n a h x‖ ∂torusHaar) ≤ (2:ℝ)^p*(40*B*Real.log l) := by
  classical
  rw [D.indices_eq_product,sum_product]
  simp only [norm_signedPiece,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => integral_nonneg (fun x => norm_nonneg (D.piece n i x)))).trans
  exact (classPiece_mass_le (D.Q n) D.c (D.Y n) ((D.memLp n).integrable (by norm_num))).trans (D.mass n)

end ReconstructionPartition
end Littlewood
