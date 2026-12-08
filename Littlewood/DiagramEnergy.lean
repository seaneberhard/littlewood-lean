module

public import Littlewood.DiagramSites

@[expose] public section

/-! The two-torus energy in Definition 4.8. A diagram is recorded by
the finite sites at which its Laurent coefficients differ from Ψ.
The signed polynomial and its energy are independent of the window
used to bound the two rays. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped Classical
namespace Littlewood
namespace Diagrams

def Ray.defects (r : Ray) : Finset ℤ :=
  (Icc (min 0 r.left) (max 0 r.right)).filter (fun k => (r.coeff k=true) ≠ (0 ≤ k))

theorem Ray.mem_defects (r : Ray) (k : ℤ) : k ∈ r.defects ↔ (r.coeff k=true) ≠ (0 ≤ k) := by
  rw [Ray.defects,mem_filter,and_iff_right_iff_imp]; intro hd
  apply mem_Icc.mpr
  constructor
  · by_contra h; have lo := lt_of_not_ge h
    have below := r.below k (lo.trans_le (min_le_right ..))
    exact hd (by simp [below,not_le_of_gt (lo.trans_le (min_le_left ..))])
  · by_contra h; have hi := lt_of_not_ge h
    have above := r.above k ((le_max_right ..).trans hi.le)
    exact hd (by simp [above,(le_max_left ..).trans hi.le])

def Diagram.sites (G : Diagram) : Finset (ℤ × ℤ) :=
  (G.α.defects.image (fun k => (k,0))) ∪ (G.β.defects.image (fun k => (k,1))) ∪ G.extra

theorem Diagram.mem_sites (G : Diagram) (k m : ℤ) :
    (k,m) ∈ G.sites ↔ if m=0 then k ∈ G.α.defects else if m=1 then k ∈ G.β.defects else (k,m) ∈ G.extra := by
  have mem (s : Finset ℤ) (v : ℤ) :
      (k,m) ∈ s.image (fun i => (i,v)) ↔ k ∈ s ∧ m=v := by
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      cases e
      exact ⟨hi,rfl⟩
    · rintro ⟨hk,rfl⟩
      exact mem_image.mpr ⟨k,hk,rfl⟩
  simp only [Diagram.sites,mem_union,mem]
  by_cases z : m=0
  · subst m
    have hx : (k,0) ∉ G.extra := fun h => (G.off_rays _ h).1 rfl
    simp [hx]
  by_cases o : m=1
  · subst m
    have hx : (k,1) ∉ G.extra := fun h => (G.off_rays _ h).2 rfl
    simp [hx]
  simp [z,o]

theorem Diagram.sites_rowValue (G : Diagram) (k m : ℤ) :
    (sitesDiagram G.sites).rowValue k m=G.rowValue k m := by
  simp only [sitesDiagram_row,G.mem_sites]
  by_cases z : m=0
  · subst m; cases h : G.α.coeff k <;> by_cases hk : 0 ≤ k <;> simp [Diagram.rowValue,Ray.rowValue,baselineRow,insideCore,Ray.mem_defects,h,hk]
  by_cases o : m=1
  · subst m; cases h : G.β.coeff k <;> by_cases hk : 0 ≤ k <;> simp [Diagram.rowValue,Ray.rowValue,baselineRow,insideCore,Ray.mem_defects,h,hk,lt_iff_not_ge]
  simp [Diagram.rowValue,baselineRow,insideCore,z,o]

theorem sitesDiagram_sites (X : Finset (ℤ × ℤ)) : (sitesDiagram X).sites=X := by
  ext ⟨k,m⟩
  have eq := (sitesDiagram X).sites_rowValue k m
  rw [sitesDiagram_row,sitesDiagram_row,add_right_inj] at eq
  by_cases h : (k,m) ∈ X <;> by_cases hh : (k,m) ∈ (sitesDiagram X).sites <;> by_cases hc : insideCore k m <;> simp_all

def exponent (p : ℤ × ℤ) (i : Bool) : ℤ := if i then p.2 else p.1

def sitePolynomial (X : Finset (ℤ × ℤ)) : C(UnitAddTorus Bool,ℂ) :=
  ∑ p ∈ X,(if insideCore p.1 p.2 then (-1:ℂ) else 1) • mFourier (exponent p)

def Diagram.eval (G : Diagram) (z : UnitAddTorus Bool) : ℂ := intervalModel z+sitePolynomial G.sites z

def Diagram.energy (G : Diagram) : ℝ := ∫ z,‖G.eval z‖-‖intervalModel z‖ ∂productHaar Bool

theorem Diagram.integrable_excess (G : Diagram) :
    Integrable (fun z => ‖G.eval z‖-‖intervalModel z‖) (productHaar Bool) := by
  have mb : Measurable intervalModel := (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply true))).div
    (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply false)))
  exact Integrable.mono' (integrable_const ‖sitePolynomial G.sites‖)
    (((mb.add (sitePolynomial G.sites).continuous.measurable).norm.sub mb.norm).aestronglyMeasurable)
    (.of_forall fun z => by change |‖intervalModel z+sitePolynomial G.sites z‖-‖intervalModel z‖| ≤ _
                            exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact (sitePolynomial G.sites).norm_coe_le_norm z))

end Diagrams

theorem DefectSequence.diagram_polynomial {a b r : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (M : DefectIndex a b → Fin r → ℤ)
    (stable : ∀ c : DefectIndex a b → ℤ,∀ᶠ n in Filter.atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) :
    Diagrams.sitePolynomial ((resonantSites M).image (siteExponent M))=resonantPolynomial M := by
  obtain ⟨inj,_⟩ := D.resonant_diagram φ hφ M stable
  rw [Diagrams.sitePolynomial,sum_image inj,resonantPolynomial]
  apply sum_congr rfl; intro s hs
  have dual : Diagrams.exponent (siteExponent M s)=siteCoordinates M s := by funext i; cases i <;> rfl
  have e := congrFun (coordinate_spec hs)
  have match' (j) : M (.inr s) j=(siteExponent M s).1*M (.inl false) j+(siteExponent M s).2*M (.inl true) j := by
    simpa only [dualMatrix,Fintype.sum_bool,siteExponent,coreMatrix,add_comm] using e j
  have sign := resonant_sign D φ hφ M stable s _ _ match'
  rw [dual]; cases s <;> simp [sign,siteWeight]

theorem DefectSequence.diagram_energy {a b r : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (M : DefectIndex a b → Fin r → ℤ)
    (stable : ∀ c : DefectIndex a b → ℤ,∀ᶠ n in Filter.atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) :
    let X := (resonantSites M).image (siteExponent M)
    (Diagrams.sitesDiagram X).energy=resonantExcess M := by
  intro X
  have polynomial : Diagrams.sitePolynomial X=resonantPolynomial M := D.diagram_polynomial φ hφ M stable
  simp only [Diagrams.Diagram.energy,Diagrams.Diagram.eval,Diagrams.sitesDiagram_sites,polynomial,resonantExcess]

/-- The projected diagram constructed from a hypothetical failure of
Theorem 4.1 has nonpositive energy. It can still be an interval diagram. -/
theorem nonpositive_diagram_of_no_gap (gr : PrimeGreenRuzsa) (fail : ¬ ExactGap) :
    ∃ (a b r : ℕ) (D : DefectSequence a b) (φ : ℕ → ℕ) (M : DefectIndex a b → Fin r → ℤ), StrictMono φ ∧
      (∀ c : DefectIndex a b → ℤ,∀ᶠ n in Filter.atTop,
        ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) ∧
      (Diagrams.sitesDiagram ((resonantSites M).image (siteExponent M))).energy ≤ 0 := by
  obtain ⟨a,b,⟨D⟩⟩ := defect_sequence_of_no_gap gr fail
  obtain ⟨φ,r,M,hφ,ev,mp,_,nonpos⟩ := D.limit_excess
  exact ⟨a,b,r,D,φ,M,hφ,ev,((D.diagram_energy φ hφ M ev).le.trans (resonant_excess_le M mp)).trans nonpos⟩

end Littlewood
