module

public import Littlewood.PrimeGreenRuzsa
public import ChangFreimanRuzsa.Explicit

@[expose] public section

/-! Deduction of the cyclic small-doubling theorem from Gabriel Dahia's
formalization of Chang's integer Freiman theorem. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

private def liftResidue {q : ℕ} (x : ZMod q) : ℤ := x.val

/-- Sums of least representatives lie in two translates of the lifted sumset. -/
private theorem card_lift_add {q : ℕ} [NeZero q] (X : Finset (ZMod q)) :
    (X.image liftResidue + X.image liftResidue).card ≤ 2 * (X + X).card := by
  let S := X + X
  have sub : X.image liftResidue + X.image liftResidue ⊆
      S.image liftResidue ∪ S.image (fun z => liftResidue z + q) := by
    intro n hn
    obtain ⟨_, haLift, _, hbLift, rfl⟩ := mem_add.mp hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp haLift
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hbLift
    have hab : a+b ∈ S := add_mem_add ha hb
    by_cases h : a.val + b.val < q
    · apply mem_union_left
      refine mem_image.mpr ⟨a+b, hab, ?_⟩
      unfold liftResidue
      exact_mod_cast ZMod.val_add_of_lt h
    · apply mem_union_right
      refine mem_image.mpr ⟨a+b, hab, ?_⟩
      unfold liftResidue
      exact_mod_cast (ZMod.val_add_val_of_le (le_of_not_gt h)).symm
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := (two_mul _).symm

/-- Reducing the integer steps preserves every point represented by the box. -/
private theorem sum_mem_positiveOffsets {q d : ℕ} (step : Fin d → ZMod q)
    (L w : Fin d → ℕ) (hw : w ≤ L) :
    (∑ i, w i • step i) ∈ positiveOffsets (List.ofFn fun i => (step i, L i)) := by
  induction d with
  | zero => simp [positiveOffsets]
  | succ d ih =>
    rw [List.ofFn_succ, positiveOffsets, Fin.sum_univ_succ]
    apply add_mem_add _ (ih (fun i => step i.succ) (fun i => L i.succ)
      (fun i => w i.succ) (fun i => hw i.succ))
    exact mem_image.mpr ⟨(w 0 : ℤ), mem_Icc.mpr ⟨by positivity, by exact_mod_cast hw 0⟩,
      by simp⟩

/-- Green–Ruzsa in the precise form used by the Littlewood formalization. -/
theorem primeGreenRuzsa : PrimeGreenRuzsa := by
  intro K _
  let κ : ℝ := max 2 (2*K)
  let C := Real.exp (2 * 10^11 * κ^2 * (1+Real.log κ)^3 + 2*κ*Real.log 2)
  let J : ℕ := ⌈max (2*κ-1) C⌉₊
  have hJ : max (2*κ-1) C ≤ (J : ℝ) := Nat.le_ceil _
  refine ⟨J, ?_⟩
  intro q hq X hX hdbl
  letI : NeZero q := ⟨hq.ne_zero⟩
  let Y := X.image liftResidue
  have hcard : Y.card = X.card := card_image_of_injective _ (fun a b h =>
    ZMod.val_injective q (by exact_mod_cast (show (a.val : ℤ) = b.val from h)))
  have hYY : ((Y+Y).card : ℝ) ≤ κ * Y.card := by
    rw [hcard]
    calc
      _ ≤ 2 * ((X+X).card : ℝ) := by exact_mod_cast card_lift_add X
      _ ≤ 2 * (K * X.card) := by linarith only [hdbl]
      _ = (2*K) * X.card := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  obtain ⟨P, hP, hYP, hrank, hsize⟩ :=
    ChangFreimanRuzsa.exists_tProperGAP_subset_dim_le_card_le Y (hX.image _)
      (t := 2) (by decide) (le_max_left ..) hYY
  have hproper : P.Proper 1 := ConvexProgression.Proper.mono
    (by rw [P.body_eq]; exact ConvexBody.zero_mem_box _) (by norm_num) (by norm_num) hP
  let s := List.ofFn fun i => ((P.step i : ZMod q), P.bound i)
  have hbox : boxSize s = P.size := by
    simp [s, boxSize, List.map_ofFn, Fin.prod_ofFn, GAP.size, Function.comp_def]
  refine ⟨⊥, (P.origin : ZMod q), s, ?_, ?_, ?_⟩
  · simpa [s] using (Nat.cast_le (α := ℝ)).mp (hrank.trans ((le_max_left ..).trans hJ))
  · simpa [hbox, ← GAP.card_eq_size hproper, hcard] using
      (show (P.toFinset.card : ℝ) ≤ (J : ℝ) * X.card from
        (show (P.toFinset.card : ℝ) ≤ C * X.card by simpa [C, hcard] using hsize).trans
          (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hJ) (by positivity)))
  · intro x hx
    have hxP := hYP (mem_image.mpr ⟨x, hx, rfl⟩)
    obtain ⟨w, hw, he⟩ := GAP.mem_iff_exists_eval.mp (ConvexProgression.mem_toFinset.mp hxP)
    refine ⟨0, zero_mem _, _, sum_mem_positiveOffsets (fun i => (P.step i : ZMod q))
      P.bound w hw, ?_⟩
    simpa [GAP.eval, liftResidue, nsmul_eq_mul] using
      (congrArg (fun z : ℤ => (z : ZMod q)) he).symm

end Littlewood
