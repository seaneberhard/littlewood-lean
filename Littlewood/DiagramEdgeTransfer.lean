module

public import Littlewood.WideDiagrams
public import Littlewood.DiagramEnergy

@[expose] public section

/-! The auxiliary diagram in Proposition 4.13(a). The two supporting
lines are separated by more than one horizontal lattice step. Copy the
neighboring coefficient onto each of the two affected columns in a row. -/
noncomputable section
open Finset
open scoped Classical
namespace Littlewood.Diagrams

def level (p q k m : ℤ) : ℤ := p*k+q*m

private def sourceColumn (p q lo hi k m : ℤ) : ℤ :=
  if level p q k m=lo then k-1 else if level p q k m=hi-p then k+1 else k

private theorem source_near (p q lo hi k m : ℤ) :
    k-1 ≤ sourceColumn p q lo hi k m ∧ sourceColumn p q lo hi k m ≤ k+1 := by
  unfold sourceColumn; split_ifs <;> omega

private def Ray.copyColumns (r : Ray) (p q lo hi m : ℤ) : Ray where
  coeff k := r.coeff (sourceColumn p q lo hi k m)
  left := r.left-1
  right := r.right+1
  below := by intro k hk; apply r.below; have := source_near p q lo hi k m; omega
  above := by intro k hk; apply r.above; have := source_near p q lo hi k m; omega

private def shiftedCandidates (S : Finset (ℤ×ℤ)) : Finset (ℤ×ℤ) :=
  S ∪ S.image (fun v => (v.1+1,v.2)) ∪ S.image (fun v => (v.1-1,v.2))

private theorem source_candidate {S : Finset (ℤ×ℤ)} {p q lo hi k m : ℤ}
    (h : (sourceColumn p q lo hi k m,m) ∈ S) : (k,m) ∈ shiftedCandidates S := by
  unfold sourceColumn at h; unfold shiftedCandidates
  split_ifs at h with h1 h2
  · apply mem_union_left; apply mem_union_right; exact mem_image.mpr ⟨(k-1,m),h,by simp⟩
  · apply mem_union_right; exact mem_image.mpr ⟨(k+1,m),h,by simp⟩
  · exact mem_union_left _ (mem_union_left _ h)

def Diagram.edgeTransfer (G : Diagram) (p q lo hi : ℤ) : Diagram where
  α := G.α.copyColumns p q lo hi 0
  β := G.β.copyColumns p q lo hi 1
  extra := (shiftedCandidates G.extra).filter (fun v => (sourceColumn p q lo hi v.1 v.2,v.2) ∈ G.extra)
  off_rays := fun v h => G.off_rays (sourceColumn p q lo hi v.1 v.2,v.2) (mem_filter.mp h).2

theorem Diagram.edgeTransfer_row (G : Diagram) (p q lo hi k m : ℤ) :
    (G.edgeTransfer p q lo hi).rowValue k m=G.rowValue (sourceColumn p q lo hi k m) m := by
  by_cases z : m=0
  · subst m; rfl
  by_cases o : m=1
  · subst m; rfl
  simp only [Diagram.rowValue,z,o,if_false,Diagram.edgeTransfer,mem_filter]
  by_cases e : (sourceColumn p q lo hi k m,m) ∈ G.extra
  · simp [e,source_candidate e]
  · simp [e]

/-- The new coefficients are those of G minus its lower jump and plus
its upper jump translated one step to the left. This verifies the
diagram condition, including the signs on both rays, used in 4.13(a). -/
theorem Diagram.edgeTransfer_formula (G : Diagram) {p q lo hi : ℤ} (width : p < hi-lo) (k m : ℤ) :
    (G.edgeTransfer p q lo hi).rowValue k m=G.rowValue k m-
      (if level p q k m=lo then G.rowValue k m-G.rowValue (k-1) m else 0)+
      (if level p q (k+1) m=hi then G.rowValue (k+1) m-G.rowValue k m else 0) := by
  rw [G.edgeTransfer_row]; unfold sourceColumn
  have shift : level p q (k+1) m=level p q k m+p := by unfold level; ring
  rw [shift]; split_ifs <;> omega

end Littlewood.Diagrams
