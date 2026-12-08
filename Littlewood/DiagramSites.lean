module

public import Littlewood.ResonantProjection
public import Littlewood.Diagrams

@[expose] public section

/-! A finite list of resonant changes gives a genuine diagram in the
sense of Definitions 4.7 and 4.8. At both exceptional rows the change
toggles a Boolean ray. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Littlewood
namespace Diagrams

def Ray.rowValue (r : Ray) (k : ℤ) : ℤ := if r.coeff k then 1 else 0

def Diagram.rowValue (G : Diagram) (k m : ℤ) : ℤ :=
  if m=0 then G.α.rowValue k else if m=1 then -G.β.rowValue k else if (k,m) ∈ G.extra then 1 else 0

def baselineRow (k m : ℤ) : ℤ :=
  if m=0 then (if 0 ≤ k then 1 else 0) else if m=1 then -(if 0 ≤ k then 1 else 0) else 0

def toggledRay (S : Finset ℤ) : Ray where
  coeff k := decide ((0 ≤ k) ≠ (k ∈ S))
  left := -(∑ j ∈ S,|j|)-1
  right := (∑ j ∈ S,|j|)+1
  below := by
    intro k hk
    have nn : 0 ≤ ∑ j ∈ S,|j| := sum_nonneg fun _ _ => abs_nonneg _
    have ns : k ∉ S := fun h => by
      have e := single_le_sum (fun j (_ : j ∈ S) => abs_nonneg j) h; have := neg_le_abs k; omega
    simp [ns,show ¬ 0 ≤ k by omega]
  above := by
    intro k hk
    have nn : 0 ≤ ∑ j ∈ S,|j| := sum_nonneg fun _ _ => abs_nonneg _
    have ns : k ∉ S := fun h => by
      have e := single_le_sum (fun j (_ : j ∈ S) => abs_nonneg j) h; have := le_abs_self k; omega
    simp [ns,show 0 ≤ k by omega]

def sitesDiagram (X : Finset (ℤ × ℤ)) : Diagram where
  α := toggledRay ((X.filter (fun p => p.2=0)).image Prod.fst)
  β := toggledRay ((X.filter (fun p => p.2=1)).image Prod.fst)
  extra := X.filter (fun p => p.2 ≠ 0 ∧ p.2 ≠ 1)
  off_rays := fun _ hp => (mem_filter.mp hp).2

theorem sitesDiagram_row (X : Finset (ℤ × ℤ)) (k m : ℤ) :
    (sitesDiagram X).rowValue k m=baselineRow k m+
      (if (k,m) ∈ X then (if insideCore k m then -1 else 1) else 0) := by
  have row (j : ℤ) : k ∈ (X.filter (fun p => p.2=j)).image Prod.fst ↔ (k,j) ∈ X := by
    constructor
    · rintro h; obtain ⟨⟨v,w⟩,hs,rfl⟩ := mem_image.mp h
      obtain ⟨hi,eq⟩ := mem_filter.mp hs; simpa only [← eq] using hi
    · intro hi; exact mem_image.mpr ⟨(k,j),mem_filter.mpr ⟨hi,rfl⟩,rfl⟩
  by_cases z : m=0
  · subst m; by_cases hk : 0 ≤ k <;> by_cases h : (k,0) ∈ X <;>
      simp [Diagram.rowValue,baselineRow,sitesDiagram,Ray.rowValue,toggledRay,insideCore,row,hk,h]
  by_cases o : m=1
  · subst m; by_cases hk : 0 ≤ k <;> by_cases h : (k,1) ∈ X <;>
      simp [Diagram.rowValue,baselineRow,sitesDiagram,Ray.rowValue,toggledRay,insideCore,row,hk,h,lt_iff_not_ge]
  by_cases h : (k,m) ∈ X <;> simp [Diagram.rowValue,baselineRow,sitesDiagram,insideCore,z,o,h]

end Diagrams

def siteExponent {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) (s : DefectSite a b) : ℤ × ℤ :=
  (siteCoordinates M s false,siteCoordinates M s true)

private theorem coordinates_eq {a b r : ℕ} {M : DefectIndex a b → Fin r → ℤ} {s : DefectSite a b} (hs : s ∈ resonantSites M)
    (j : Fin r) : M (.inr s) j=(siteExponent M s).1*M (.inl false) j+(siteExponent M s).2*M (.inl true) j := by
  have eq := congrFun (coordinate_spec hs) j
  simpa only [dualMatrix,Fintype.sum_bool,siteExponent,coreMatrix,add_comm] using eq

theorem DefectSequence.resonant_diagram {a b r : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (M : DefectIndex a b → Fin r → ℤ)
    (stable : ∀ c : DefectIndex a b → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) :
    let R := resonantSites M
    let X := R.image (siteExponent M)
    Set.InjOn (siteExponent M) R ∧ ∀ k m : ℤ,(Diagrams.sitesDiagram X).rowValue k m=Diagrams.baselineRow k m+
      ∑ s ∈ R,if siteExponent M s=(k,m) then (if s.isRight then (-1:ℤ) else 1) else 0 := by
  intro R X
  have relation (s) (hs : s ∈ R) := (resonant_relation D φ M stable s (siteExponent M s).1 (siteExponent M s).2).mono
    (fun _ hn => hn.mpr (coordinates_eq hs))
  have inj : Set.InjOn (siteExponent M) R := by
    intro i hi j hj eq
    obtain ⟨n,et,es⟩ := ((relation i hi).and (relation j hj)).exists
    rw [eq] at et; exact D.sitePoint_injective _ (et.trans es.symm)
  refine ⟨inj,?_⟩; intro k m
  rw [Diagrams.sitesDiagram_row]; apply congrArg (Diagrams.baselineRow k m + ·)
  by_cases h : (k,m) ∈ X
  · obtain ⟨s,hs,same⟩ := mem_image.mp h
    have sign := resonant_sign D φ hφ M stable s (siteExponent M s).1 (siteExponent M s).2 (coordinates_eq hs)
    rw [same] at sign
    rw [if_pos h,sum_eq_single s,if_pos same]; simp only [sign]
    · intro t ht ne; rw [if_neg (fun ee => ne (inj ht hs (ee.trans same.symm)))]
    · exact fun nope => (nope hs).elim
  · rw [if_neg h]; symm; apply sum_eq_zero; intro s hs
    exact if_neg fun eq => h (mem_image.mpr ⟨s,hs,eq⟩)

end Littlewood
