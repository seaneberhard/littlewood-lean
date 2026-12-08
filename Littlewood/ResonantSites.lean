module

public import Littlewood.DefectLimit

@[expose] public section

/-! The sign test for resonant defect characters in the proof of
Theorem 4.1. The two boundary rows have opposite orientations. -/
noncomputable section
open Finset Filter
namespace Littlewood

def insideCore (k m : ℤ) : Prop := (m=0 ∧ 0 ≤ k) ∨ (m=1 ∧ k<0)

theorem core_row_test (k m : ℤ) {L : ℕ} (large : |k| < (L:ℤ)) :
    (0 ≤ k+m*L ∧ k+m*L < L) ↔ insideCore k m := by
  have p : (0:ℤ) < L := (abs_nonneg k).trans_lt large
  have hk := abs_lt.mp large
  by_cases z : m=0
  · simp [z,insideCore,hk.2]
  by_cases o : m=1
  · simp [o,insideCore]; omega
  simp only [insideCore,z,o,false_and,or_self,iff_false,not_and]
  intro lo hi
  rcases le_total m 0 with h|h
  · have m' : m ≤ -1 := by omega
    have e := mul_le_mul_of_nonneg_right m' p.le; linarith only [e,lo,hk.2]
  · have m' : 2 ≤ m := by omega
    have e := mul_le_mul_of_nonneg_right m' p.le; linarith only [e,hi,hk.1]

private theorem core_multiple (p : AP) (q : ℤ) :
    p.first+q*p.step ∈ p.points ↔ 0 ≤ q ∧ q<p.length := by
  have pp : (0:ℤ)<p.step := by exact_mod_cast p.step_pos
  constructor
  · intro h; obtain ⟨l,hl,eq⟩ := mem_image.mp h
    have eql : (l:ℤ)=q := mul_right_cancel₀ pp.ne' (add_left_cancel eq)
    rw [← eql]; exact ⟨Int.natCast_nonneg _,by exact_mod_cast mem_range.mp hl⟩
  · rintro ⟨lo,hi⟩
    exact mem_image.mpr ⟨q.toNat,mem_range.mpr (by omega),by simp [Int.toNat_of_nonneg lo]⟩

abbrev DefectSite (a b : ℕ) := Fin a ⊕ Fin b

def DefectSequence.sitePoint {a b : ℕ} (D : DefectSequence a b) (n : ℕ) : DefectSite a b → ℤ
  | .inl j => ((D.added n).symm j).val
  | .inr j => ((D.removed n).symm j).val

theorem DefectSequence.sitePoint_injective {a b : ℕ} (D : DefectSequence a b) (n : ℕ) :
    Function.Injective (D.sitePoint n) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl ((D.added n).symm.injective (Subtype.ext h))
    | inr j =>
      change ((D.added n).symm i).val=((D.removed n).symm j).val at h
      exact False.elim ((mem_sdiff.mp ((D.added n).symm i).property).2 (h.symm ▸ (mem_sdiff.mp ((D.removed n).symm j).property).1))
  | inr i =>
    cases j with
    | inl j =>
      change ((D.removed n).symm i).val=((D.added n).symm j).val at h
      exact False.elim ((mem_sdiff.mp ((D.added n).symm j).property).2 (h ▸ (mem_sdiff.mp ((D.removed n).symm i).property).1))
    | inr j => exact congrArg Sum.inr ((D.removed n).symm.injective (Subtype.ext h))

/-- A site character equals z^k w^m exactly when its translated
frequency eventually has index k+mL in the progression lattice. -/
theorem resonant_relation {a b r : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (M : DefectIndex a b → Fin r → ℤ)
    (stable : ∀ c : DefectIndex a b → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (s : DefectSite a b) (k m : ℤ) : ∀ᶠ n in atTop,
      (D.sitePoint (φ n) s=(D.cores (φ n)).first+(k+m*(D.cores (φ n)).length)*(D.cores (φ n)).step ↔
        ∀ j,M (.inr s) j=k*M (.inl false) j+m*M (.inl true) j) := by
  classical
  let c : DefectIndex a b → ℤ := Pi.single (.inr s) 1-Pi.single (.inl false) k-Pi.single (.inl true) m
  have eval (u : DefectIndex a b → ℤ) : (∑ i,c i*u i)=u (.inr s)-k*u (.inl false)-m*u (.inl true) := by
    simp only [c,Pi.sub_apply,sub_mul,sum_sub_distrib,Pi.single_apply,ite_mul,zero_mul,one_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  have site (n : ℕ) : D.frequencies n (.inr s)=D.sitePoint n s-(D.cores n).first := by cases s <;> rfl
  filter_upwards [stable c] with n hn
  simp_rw [eval] at hn
  apply Iff.trans _ (hn.trans (forall_congr' fun j => by omega))
  rw [site]; change _ ↔ _-_-k*(D.cores (φ n)).step-m*((D.cores (φ n)).length*(D.cores (φ n)).step)=0
  constructor <;> intro eq <;> linear_combination eq

theorem resonant_sign {a b r : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (M : DefectIndex a b → Fin r → ℤ)
    (stable : ∀ c : DefectIndex a b → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (s : DefectSite a b) (k m : ℤ) (eq : ∀ j,M (.inr s) j=k*M (.inl false) j+m*M (.inl true) j) :
    insideCore k m ↔ s.isRight := by
  obtain ⟨n,rel,hn⟩ := ((resonant_relation D φ M stable s k m).and (eventually_gt_atTop k.natAbs)).exists
  let p := D.cores (φ n)
  have large : |k| < (p.length:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hn.trans_le ((hφ.id_le n).trans (D.large _))
  have id : D.sitePoint (φ n) s ∈ p.points ↔ insideCore k m := by rw [rel.mpr eq,core_multiple,core_row_test k m large]
  rw [← id]; cases s with
  | inl j =>
    have h := (mem_sdiff.mp ((D.added (φ n)).symm j).property).2
    exact iff_of_false h (by simp)
  | inr j =>
    have h := (mem_sdiff.mp ((D.removed (φ n)).symm j).property).1
    exact iff_of_true h rfl

end Littlewood
