module

public import Littlewood.IntervalRecovery

@[expose] public section

/-! Evaluation of interval diagrams on the unit two-torus. A positive or
negative displacement of either ray contributes a finite geometric sum. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped Classical
namespace Littlewood.Diagrams

private def strip (d : ℤ) : Finset ℤ :=
  (range d.natAbs).image (fun j : ℕ => min 0 d + (j:ℤ))

private theorem mem_strip (d k : ℤ) :
    k ∈ strip d ↔ ¬((d ≤ k) ↔ (0 ≤ k)) := by
  have len : (d.natAbs:ℤ)=max 0 d-min 0 d := by
    rw [Int.natCast_natAbs]; rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hd,max_eq_right hd,min_eq_left hd,sub_zero]
    · rw [abs_of_nonpos hd,max_eq_left hd,min_eq_right hd,zero_sub]
  have ends : k ∈ strip d ↔ min 0 d ≤ k ∧ k < max 0 d := by
    constructor
    · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hi : (j:ℤ)<d.natAbs := by exact_mod_cast mem_range.mp hj
      omega
    · rintro ⟨lo,hi⟩
      let j := (k-min 0 d).toNat
      have idx : (j:ℤ)=k-min 0 d := Int.toNat_of_nonneg (by omega)
      have bound : (j:ℤ)<d.natAbs := by omega
      exact mem_image.mpr ⟨j,mem_range.mpr (by exact_mod_cast bound),by omega⟩
  rw [ends]
  rcases le_total 0 d with hd|hd
  · rw [min_eq_left hd,max_eq_right hd]; omega
  · rw [min_eq_right hd,max_eq_left hd]; omega

private def stripSign (d : ℤ) : ℂ := if 0 ≤ d then -1 else 1

private theorem strip_telescopes (d : ℤ) (x : Torus) :
    (1-fourier 1 x)*(stripSign d*(∑ k ∈ strip d,fourier k x))=fourier d x-1 := by
  let u := min 0 d
  let n := d.natAbs
  let z := fourier 1 x
  have sum : (∑ k ∈ strip d,fourier k x)=fourier u x*∑ j ∈ range n,z^j := by
    rw [strip,sum_image,mul_sum]
    · apply sum_congr rfl; intro j _; rw [fourier_add,character_nat]
    · intro i _ j _ h
      exact_mod_cast add_left_cancel h
  have tel : (1-z)*(∑ j ∈ range n,z^j)=1-z^n := by linear_combination -(geom_sum_mul z n)
  rw [sum]
  calc
    _ = stripSign d * (fourier u x-(fourier u x*z^n)) := by linear_combination stripSign d * fourier u x * tel
    _ = _ := by
      rw [← character_nat,← fourier_add]
      have he := Int.natCast_natAbs d
      rcases le_total 0 d with hd|hd
      · simp [u,n,stripSign,hd,Int.natCast_natAbs,abs_of_nonneg hd,fourier_zero]
      · by_cases dz : d=0
        · simp [dz,u,n,stripSign,fourier_zero]
        have hn : ¬0 ≤ d := by omega
        simp [u,n,stripSign,hd,hn,Int.natCast_natAbs,abs_of_nonpos hd,fourier_zero]

private theorem char_site (k m : ℤ) (x : UnitAddTorus Bool) :
    mFourier (exponent (k,m)) x=fourier k (x false)*fourier m (x true) := by
  simp [mFourier,Fintype.prod_bool,exponent,mul_comm]

theorem Diagram.interval_evaluation_of_sites (G : Diagram) (a b : ℤ)
    (sites : ∀ k m : ℤ,(k,m) ∈ G.sites ↔ boundaryChange a b k m) :
    ∀ x : UnitAddTorus Bool,1-fourier 1 (x false) ≠ 0 →
      G.eval x=(fourier a (x false)-fourier b (x false)*fourier 1 (x true))/(1-fourier 1 (x false)) := by
  let row (d m : ℤ) := (strip d).image (fun k => (k,m))
  have mem (d k m j : ℤ) : (k,m) ∈ row d j ↔ k ∈ strip d ∧ m=j := by
    simp [row,mem_image,eq_comm]
  have eq : G.sites=row a 0 ∪ row b 1 := by
    ext ⟨k,m⟩; rw [sites,mem_union,mem,mem,mem_strip,mem_strip,boundaryChange]; tauto
  have disj : Disjoint (row a 0) (row b 1) := by
    apply disjoint_left.mpr
    rintro ⟨k,m⟩ h₀ h₁
    have := ((mem ..).mp h₀).2; have := ((mem ..).mp h₁).2; omega
  intro x hz
  let z := x false
  let w := fourier 1 (x true)
  let term (p : ℤ × ℤ) := (if insideCore p.1 p.2 then (-1:ℂ) else 1)*mFourier (exponent p) x
  have split : sitePolynomial G.sites x=(∑ p ∈ row a 0,term p)+∑ p ∈ row b 1,term p := by
    simp only [sitePolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,eq,sum_union disj,ContinuousMap.add_apply,term]
  have block (d m : ℤ) (c : ℂ) (entry : ∀ k ∈ strip d,term (k,m)=c*fourier k z) :
      (∑ p ∈ row d m,term p)=c*∑ k ∈ strip d,fourier k z := by
    dsimp only [row]; rw [sum_image,mul_sum]
    · exact sum_congr rfl entry
    · exact fun i _ j _ e => congrArg Prod.fst e
  have left : (∑ p ∈ row a 0,term p)=stripSign a*∑ k ∈ strip a,fourier k z := by
    apply block; intro k hk; have hd := (mem_strip a k).mp hk
    by_cases ha : 0 ≤ a
    · have hk : 0 ≤ k := by omega
      simp [term,insideCore,char_site,fourier_zero,stripSign,ha,hk,z]
    · have hk : ¬0 ≤ k := by omega
      simp [term,insideCore,char_site,fourier_zero,stripSign,ha,hk,z]
  have right : (∑ p ∈ row b 1,term p)=(-w*stripSign b)*∑ k ∈ strip b,fourier k z := by
    apply block; intro k hk; have hd := (mem_strip b k).mp hk
    by_cases hb : 0 ≤ b
    · have hk : ¬k<0 := by omega
      simp [term,insideCore,char_site,stripSign,hb,hk,z,w,mul_comm]
    · have hk : k<0 := by omega
      simp [term,insideCore,char_site,stripSign,hb,hk,z,w,mul_comm]
  rw [Diagram.eval,split,left,right]
  apply (eq_div_iff hz).mpr
  change ((1-w)/(1-fourier 1 z)+_)*(1-fourier 1 z)=_
  rw [add_mul,div_mul_cancel₀ _ hz]
  linear_combination strip_telescopes a z - w * strip_telescopes b z

theorem Diagram.interval_evaluation (G : Diagram) (h : G.IsInterval) :
    ∃ a b : ℤ,∀ x : UnitAddTorus Bool,1-fourier 1 (x false) ≠ 0 →
      G.eval x=(fourier a (x false)-fourier b (x false)*fourier 1 (x true))/(1-fourier 1 (x false)) := by
  obtain ⟨a,b,sites⟩ := G.interval_sites h
  exact ⟨a,b,G.interval_evaluation_of_sites a b sites⟩

end Littlewood.Diagrams
