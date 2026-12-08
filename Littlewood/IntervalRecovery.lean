module

public import Littlewood.DiagramEnergy

@[expose] public section

/-! Specialization of an interval diagram back to the integer progression.
Simple rays can shift either end of the original progression by a fixed
number of lattice steps. For large lengths the two altered ends are disjoint. -/
noncomputable section
open Finset Filter
open scoped Classical symmDiff
namespace Littlewood
namespace Diagrams

def Diagram.IsInterval (G : Diagram) : Prop := G.SimpleRays ∧ G.extra=∅

def boundaryChange (a b k m : ℤ) : Prop :=
  (m=0 ∧ ¬((a ≤ k) ↔ (0 ≤ k))) ∨ (m=1 ∧ ¬((b ≤ k) ↔ (0 ≤ k)))

theorem Diagram.interval_sites (G : Diagram) (h : G.IsInterval) :
    ∃ a b : ℤ,∀ k m : ℤ,(k,m) ∈ G.sites ↔ boundaryChange a b k m := by
  obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hx⟩ := h
  refine ⟨a,b,?_⟩; intro k m
  rw [G.mem_sites]
  by_cases z : m=0 <;> by_cases o : m=1 <;>
    simp [z,o,Ray.mem_defects,ha,hb,hx,boundaryChange,propext_iff] at *

end Diagrams
open Diagrams

private def moveEnds (p : AP) (a b : ℤ) : AP :=
  ⟨p.first+a*p.step,p.step,p.step_pos,((p.length:ℤ)+b-a).toNat⟩

private theorem lattice_mem (p : AP) (q : ℤ) :
    p.first+q*p.step ∈ p.points ↔ 0 ≤ q ∧ q < p.length := by
  have step : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  constructor
  · intro h; obtain ⟨l,hl,e⟩ := mem_image.mp h
    have eq : (l:ℤ)=q := mul_right_cancel₀ step (add_left_cancel e)
    rw [← eq]; exact ⟨Int.natCast_nonneg _,by exact_mod_cast mem_range.mp hl⟩
  · rintro ⟨lo,hi⟩
    exact mem_image.mpr ⟨q.toNat,mem_range.mpr (by omega),by simp [Int.toNat_of_nonneg lo]⟩

private theorem moved_mem (p : AP) (a b q : ℤ) (large : |a|+|b| < (p.length:ℤ)) :
    p.first+q*p.step ∈ (moveEnds p a b).points ↔ a ≤ q ∧ q < (p.length:ℤ)+b := by
  let s := moveEnds p a b
  have id : p.first+q*p.step=s.first+(q-a)*s.step := by dsimp [s,moveEnds]; ring
  rw [id,lattice_mem]
  change _ ↔ _
  dsimp only [s,moveEnds]
  have := le_abs_self a
  have := neg_le_abs b
  omega

private theorem changed_index (a b L j : ℤ) (large : |a|+|b| < L) :
    (¬((a ≤ j ∧ j<L+b) ↔ (0 ≤ j ∧ j<L))) ↔
      ∃ k m : ℤ,boundaryChange a b k m ∧ j=k+m*L := by
  have := le_abs_self a; have := neg_le_abs b
  have := abs_nonneg a; have := abs_nonneg b
  constructor
  · intro h
    by_cases low : (a ≤ j) ↔ (0 ≤ j)
    · exact ⟨j-L,1,Or.inr ⟨rfl,by omega⟩,by ring⟩
    · exact ⟨j,0,Or.inl ⟨rfl,low⟩,by ring⟩
  · rintro ⟨k,m,(⟨rfl,h⟩|⟨rfl,h⟩),rfl⟩ <;> simp only [zero_mul,one_mul,add_zero] <;> omega

private theorem geometric_changes (p : AP) (a b : ℤ) (large : |a|+|b| < (p.length:ℤ)) (t : ℤ) :
    t ∈ (moveEnds p a b).points ∆ p.points ↔
      ∃ k m : ℤ,boundaryChange a b k m ∧ t=p.first+(k+m*p.length)*p.step := by
  by_cases lat : ∃ j : ℤ,t=p.first+j*p.step
  · obtain ⟨j,rfl⟩ := lat
    have step : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
    simp only [mem_symmDiff,moved_mem _ _ _ _ large,lattice_mem,add_right_inj,mul_left_inj' step]
    exact (show ((_ ∧ ¬_) ∨ (_ ∧ ¬_)) ↔ ¬(_ ↔ _) by tauto).trans (changed_index _ _ _ _ large)
  · have no (j : ℤ) := not_exists.mp lat j
    have base : t ∉ p.points := by
      intro h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact lat ⟨j,rfl⟩
    have moved : t ∉ (moveEnds p a b).points := by
      intro h; obtain ⟨j,_,rfl⟩ := mem_image.mp h
      apply lat; refine ⟨a+j,?_⟩; dsimp [moveEnds]; ring
    simp [mem_symmDiff,base,moved,no]

theorem DefectSequence.mem_change {u v : ℕ} (D : DefectSequence u v) (n : ℕ) (t : ℤ) :
    t ∈ D.sets n ∆ (D.cores n).points ↔ ∃ s,D.sitePoint n s=t := by
  rw [mem_symmDiff]
  constructor
  · rintro (h|h)
    · let x : ↥(D.sets n \ (D.cores n).points : Finset ℤ) := ⟨t,mem_sdiff.mpr h⟩
      exact ⟨.inl (D.added n x),congrArg Subtype.val ((D.added n).symm_apply_apply x)⟩
    · let x : ↥((D.cores n).points \ D.sets n : Finset ℤ) := ⟨t,mem_sdiff.mpr h⟩
      exact ⟨.inr (D.removed n x),congrArg Subtype.val ((D.removed n).symm_apply_apply x)⟩
  · rintro ⟨s,rfl⟩
    cases s with
    | inl j => exact .inl (mem_sdiff.mp ((D.added n).symm j).property)
    | inr j => exact .inr (mem_sdiff.mp ((D.removed n).symm j).property)

/-- A counterexample sequence giving an interval after projection must
have a defect outside the lattice spanned by the two endpoints. -/
theorem DefectSequence.off_lattice_of_interval {u v r : ℕ} (D : DefectSequence u v) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (M : DefectIndex u v → Fin r → ℤ)
    (stable : ∀ c : DefectIndex u v → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (interval : (sitesDiagram ((resonantSites M).image (siteExponent M))).IsInterval) :
    ∃ s : DefectSite u v,s ∉ resonantSites M := by
  by_contra! hall
  let X := (resonantSites M).image (siteExponent M)
  obtain ⟨a,b,ends⟩ := Diagram.interval_sites _ interval
  have sites (k m : ℤ) : (k,m) ∈ X ↔ boundaryChange a b k m := by simpa only [sitesDiagram_sites] using ends k m
  have ev (s : DefectSite u v) :
      ∀ᶠ n in atTop,D.sitePoint (φ n) s=(D.cores (φ n)).first+
        ((siteExponent M s).1+(siteExponent M s).2*(D.cores (φ n)).length)*(D.cores (φ n)).step := by
    apply (resonant_relation D φ M stable s _ _).mono
    intro n hn; apply hn.mpr; intro j
    have e := congrFun (coordinate_spec (hall s)) j
    simpa only [dualMatrix,Fintype.sum_bool,siteExponent,coreMatrix,add_comm] using e
  obtain ⟨n,rel,hl⟩ := ((eventually_all.mpr ev).and (eventually_gt_atTop (a.natAbs+b.natAbs))).exists
  let p := D.cores (φ n)
  have large : |a|+|b| < (p.length:ℤ) := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs,← Nat.cast_add]
    exact_mod_cast hl.trans_le ((hφ.id_le n).trans (D.large _))
  apply D.nonprogression (φ n)
  refine ⟨moveEnds p a b,?_⟩
  have same (t : ℤ) : t ∈ D.sets (φ n) ∆ p.points ↔ t ∈ (moveEnds p a b).points ∆ p.points := by
    rw [D.mem_change,geometric_changes _ _ _ large]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,_,(sites _ _).mp (mem_image.mpr ⟨s,hall s,rfl⟩),rel s⟩
    · rintro ⟨k,m,h,rfl⟩
      obtain ⟨s,_,eq⟩ := mem_image.mp ((sites k m).mpr h)
      exact ⟨s,by simpa only [eq] using rel s⟩
  ext t
  have e := same t
  simp only [mem_symmDiff] at e
  tauto

end Littlewood
