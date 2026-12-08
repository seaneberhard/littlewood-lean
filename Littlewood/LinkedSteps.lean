module

public import Littlewood.BlockModulus

@[expose] public section

/-! Linked step classes in the proof of Proposition 2.27. -/
noncomputable section
open Finset
namespace Littlewood
variable {ι : Type*} [Fintype ι]

def StepLinked (d : ι → ℕ) (Λ : ℝ) (i j : ι) : Prop :=
  (max (d i) (d j):ℕ) ≤ Λ*(Nat.gcd (d i) (d j):ℝ)

def stepClass (d : ι → ℕ) (Λ : ℝ) (i : ι) : Finset ι := by
  classical exact univ.filter (Relation.EqvGen (StepLinked d Λ) i)

theorem mem_stepClass (d : ι → ℕ) (Λ : ℝ) (i j : ι) :
    j ∈ stepClass d Λ i ↔ Relation.EqvGen (StepLinked d Λ) i j := by classical simp [stepClass]

omit [Fintype ι] in
private theorem linked_lcm {d : ι → ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) {i j : ι} (h : StepLinked d Λ i j)
    {q : ℕ} (hq : 0 < q) (hi : d i ∣ q) : (Nat.lcm q (d j):ℝ) ≤ Λ*q := by
  have hp := Nat.gcd_pos_of_pos_left (d j) hq
  have g := Nat.le_of_dvd hp (Nat.gcd_dvd_gcd_of_dvd_left (d j) hi)
  have hh : (d j:ℝ) ≤ Λ*(q.gcd (d j):ℝ) :=
    (show (d j:ℝ) ≤ (max (d i) (d j):ℕ) by exact_mod_cast le_max_right ..).trans
      (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast g) hΛ))
  have mul : (q.gcd (d j):ℝ)*(q.lcm (d j):ℝ) = q*(d j:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm q (d j)
  apply (le_of_mul_le_mul_left (a := (q.gcd (d j):ℝ)) _ (by exact_mod_cast hp))
  rw [mul]; nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q)]

/-- The lcm divided by *any* step in a linked class of r terms is at
most Λ^(r−1). Distinct classes are separated by the gcd ratio. -/
theorem linked_class_modulus (d : ι → ℕ) (hd : ∀ i, 0 < d i) {Λ : ℝ} (hΛ : 1 ≤ Λ) (i : ι) :
    (∀ j ∈ stepClass d Λ i, (((stepClass d Λ i).lcm d:ℕ):ℝ) ≤ Λ^((stepClass d Λ i).card-1)*d j) ∧
    ∀ j ∈ stepClass d Λ i, ∀ s ∉ stepClass d Λ i, Λ*(Nat.gcd (d j) (d s):ℝ) < (max (d j) (d s):ℕ) := by
  classical
  let C := stepClass d Λ i
  have hpos : 0 ≤ Λ := by linarith
  have extend (a b : ι) (ha : a ∈ C) (hab : StepLinked d Λ a b) : b ∈ C :=
    (mem_stepClass ..).mpr (.trans _ _ _ ((mem_stepClass ..).mp ha) (.rel _ _ hab))
  refine ⟨?_,fun j hj s hs => lt_of_not_ge fun h => hs (extend j s hj h)⟩
  intro j hj
  let good := C.powerset.filter (fun S => j ∈ S ∧ ((S.lcm d:ℕ):ℝ) ≤ Λ^(S.card-1)*d j)
  have hbase : {j} ∈ good := by simp [good,hj,C]
  obtain ⟨S,hS,largest⟩ := good.exists_max_image card ⟨_,hbase⟩
  obtain ⟨hsub,hjS,hbound⟩ := mem_filter.mp hS
  have hSC : S ⊆ C := mem_powerset.mp hsub
  suffices eq : S = C by simpa only [eq] using hbound
  have closed (a b : ι) (ha : a ∈ S) (hab : StepLinked d Λ a b) : b ∈ S := by
    apply Classical.byContradiction
    intro hb
    have hp : 0 < S.lcm d := Nat.pos_of_ne_zero fun hz => by
      obtain ⟨z,_,h⟩ := Finset.lcm_eq_zero_iff.mp hz; exact (hd z).ne' h
    have hq := linked_lcm hpos hab hp (Finset.dvd_lcm ha)
    have hm : (((insert b S).lcm d:ℕ):ℝ) ≤ Λ^((insert b S).card-1)*d j := by
      rw [lcm_insert,card_insert_of_notMem hb]
      change ((d b).lcm (S.lcm d):ℝ) ≤ _
      rw [Nat.lcm_comm]
      apply hq.trans ((mul_le_mul_of_nonneg_left hbound hpos).trans_eq ?_)
      have hspos := card_pos.mpr (show S.Nonempty from ⟨j,hjS⟩)
      have e : S.card+1-1=(S.card-1)+1 := by omega
      rw [e,pow_succ]; ring
    have hgood : insert b S ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (extend a b (hSC ha) hab) hSC),mem_insert_of_mem hjS,hm⟩
    exact (not_lt_of_ge (largest _ hgood)) (card_lt_card (ssubset_insert hb))
  have stable (x y : ι) (h : Relation.EqvGen (StepLinked d Λ) x y) : x ∈ S ↔ y ∈ S := by
    induction h with
    | rel a b h =>
      exact ⟨fun ha => closed a b ha h,fun hb => closed b a hb (by simpa only [StepLinked,max_comm (d b),Nat.gcd_comm (d b)] using h)⟩
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  apply Subset.antisymm hSC
  intro b hb
  exact (stable i b ((mem_stepClass ..).mp hb)).mp ((stable i j ((mem_stepClass ..).mp hj)).mpr hjS)

end Littlewood
