module

public import Littlewood.NonwideGeometry
public import Littlewood.DiagramEdgeMahler
public import Littlewood.IntervalDiagram

@[expose] public section

/-! The two-variable numerator for the width-one strip of Lemma 4.16. -/
noncomputable section
open Finset MeasureTheory Polynomial
open scoped Classical
namespace Littlewood.Diagrams

namespace Strip

def numerator (n i j : ℕ) (c w : ℂ) : ℂ[X] := C c*(1-X^n)+X^i-C w*X^j

def rowSum (S : Finset ℤ) (v : Torus) := ∑ m ∈ S,fourier m v

theorem chart_preserves (n q : ℤ) (np : 0<n) :
    MeasurePreserving (edgeCoords n q 0 1) (torusHaar.prod torusHaar) (productHaar Bool) := by
  apply AddMonoidHom.measurePreserving
  · apply continuous_pi; intro i; cases i <;> dsimp [edgeCoords] <;> fun_prop
  · intro y
    obtain ⟨x,hx⟩ := DivisibleBy.surjective_smul Torus ℤ np.ne' (y false)
    refine ⟨(y true-q • x,x),?_⟩
    funext i; cases i <;> simp [edgeCoords,hx]
  · simp

theorem with_extra (G : Diagram) {a b : ℤ}
    (ha : ∀ k, G.α.coeff k=true ↔ a ≤ k) (hb : ∀ k,G.β.coeff k=true ↔ b ≤ k)
    (x : UnitAddTorus Bool) (regular : 1-fourier 1 (x false) ≠ 0) :
    G.eval x=(fourier a (x false)-fourier b (x false)*fourier 1 (x true))/(1-fourier 1 (x false))+
      ∑ B ∈ G.extra,faceWave B x := by
  let H : Diagram := ⟨G.α,G.β,∅,by simp⟩
  have sites (k m : ℤ) : (k,m) ∈ H.sites ↔ boundaryChange a b k m := by
    rw [H.mem_sites]; by_cases z : m=0 <;> by_cases o : m=1 <;>
      simp [H,z,o,Ray.mem_defects,ha,hb,boundaryChange,propext_iff] at *
  have hs : G.sites=H.sites ∪ G.extra := by unfold Diagram.sites; simp [H]
  have disj : Disjoint H.sites G.extra := by
    apply Finset.disjoint_left.mpr; rintro ⟨k,m⟩ l r
    obtain ⟨h0,h1⟩ := G.off_rays _ r
    have s := (sites k m).mp l; simp [boundaryChange,h0,h1] at s
  let term (p : ℤ×ℤ) := (if insideCore p.1 p.2 then (-1:ℂ) else 1)*faceWave p x
  have eval (D : Diagram) : D.eval x=intervalModel x+∑ p ∈ D.sites,term p := by
    simp only [Diagram.eval,sitePolynomial,term,faceWave,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [eval,hs,sum_union disj,← add_assoc,← eval,H.interval_evaluation_of_sites a b sites x regular]
  congr 1; apply sum_congr rfl; intro p hp
  obtain ⟨h0,h1⟩ := G.off_rays _ hp; simp [term,insideCore,h0,h1]

end Strip

/-- After the Haar-preserving change of variables, the denominator is
1-x^n, the two ray terms have degrees i,j, and all the extra terms form one circle polynomial. -/
structure StripPresentation (G : Diagram) where
  n : ℕ
  i : ℕ
  j : ℕ
  pos : 0<n
  left_le : i ≤ n
  right_le : j ≤ n
  coincident : i=j → n=1
  q : ℤ
  shift : ℤ
  rows : Finset ℤ
  nonempty : rows.Nonempty
  off : ∀ m ∈ rows,m ≠ 0 ∧ m ≠ 1
  contact : (i=0 ∨ i=n ∨ j=0 ∨ j=n) ∨ 1<rows.card
  eval : ∀ v x : Torus,1-fourier (n:ℤ) x ≠ 0 →
    G.eval (edgeCoords (n:ℤ) q 0 1 (v,x))=fourier shift x*
      (Strip.numerator n i j (Strip.rowSum rows v) (fourier 1 v)).eval (fourier 1 x)/(1-fourier (n:ℤ) x)

theorem Diagram.strip_presentation (G : Diagram) (nw : ¬G.Wide) (ni : ¬G.IsInterval) :
    Nonempty (StripPresentation G) := by
  have sr : G.SimpleRays := by by_contra ns; exact nw (G.wide_of_not_simple ns)
  have ex : G.extra.Nonempty := nonempty_iff_ne_empty.mpr fun h => ni ⟨sr,h⟩
  obtain ⟨A,hA⟩ := ex
  obtain ⟨p,q,l,pp,gcd,strip,extra,C,cjump,distinct,hit⟩ := G.nonwide_strip_contact nw hA
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sr
  have jump (r : Ray) (c : ℤ) (ray : ∀ k,r.coeff k=true ↔ c ≤ k) : r.rowValue c ≠ r.rowValue (c-1) := by
    have old : r.coeff (c-1) ≠ true := fun h => by have := (ray _).mp h; omega
    simp [Ray.rowValue,(ray _).mpr le_rfl,old]
  have low := strip (a,0) ((G.mem_jumps a 0).mpr (by simpa [Diagram.rowValue] using jump _ _ ha))
  have high := strip (b,1) ((G.mem_jumps b 1).mpr (by simpa [Diagram.rowValue] using jump _ _ hb))
  dsimp [level] at low high
  let i := (p*a-l).toNat
  let j := (p*b+q-l).toNat
  have ic : (i:ℤ)=p*a-l := Int.toNat_of_nonneg (by omega)
  have jc : (j:ℤ)=p*b+q-l := Int.toNat_of_nonneg (by omega)
  have nc : (p.toNat:ℤ)=p := Int.toNat_of_nonneg pp.le
  have cop (e : i=j) : p.toNat=1 := by
    have pq : p*(a-b)=q := by rw [e] at ic; linarith only [ic,jc]
    obtain ⟨r,s,det,_⟩ := primitive_coordinates gcd
    have one : p ∣ (1:ℤ) := ⟨s-(a-b)*r,by rw [← det,← pq]; ring⟩
    have u := Int.le_of_dvd (by norm_num : (0:ℤ)<1) one
    omega
  let rows := G.extra.image Prod.snd
  have unique (r : Ray) (c k : ℤ) (ray : ∀ d,r.coeff d=true ↔ c ≤ d) (h : r.rowValue k ≠ r.rowValue (k-1)) : k=c := by
    by_contra ne
    by_cases ck : c ≤ k
    · simp [Ray.rowValue,(ray k).mpr ck,(ray (k-1)).mpr (by omega)] at h
    · have x := mt (ray k).mp ck
      have y := mt (ray (k-1)).mp (by omega)
      simp [Ray.rowValue,x,y] at h
  have changed := (G.mem_jumps C.1 C.2).mp cjump
  have contact : (i=0 ∨ i=p.toNat ∨ j=0 ∨ j=p.toNat) ∨ 1<rows.card := by
    by_cases c0 : C.2=0
    · have k := unique G.α a C.1 ha (by simpa [Diagram.rowValue,c0] using changed)
      simp only [level,c0,k,mul_zero,add_zero] at hit; left; omega
    by_cases c1 : C.2=1
    · have k := unique G.β b C.1 hb (by simpa [Diagram.rowValue,c1] using changed)
      simp only [level,c1,k,mul_one] at hit; left; omega
    right
    have memC : C.2 ∈ rows := by
      by_contra h
      have no (k : ℤ) : (k,C.2) ∉ G.extra := fun m => h (mem_image.mpr ⟨_,m,rfl⟩)
      simp [Diagram.rowValue,c0,c1,no] at changed
    exact one_lt_card.mpr ⟨C.2,memC,A.2,mem_image.mpr ⟨A,hA,rfl⟩,distinct⟩
  refine ⟨⟨p.toNat,i,j,by omega,by omega,by omega,cop,q,l,rows,⟨A.2,mem_image.mpr ⟨A,hA,rfl⟩⟩,?_,contact,?_⟩⟩
  · intro m hm; obtain ⟨B,hB,rfl⟩ := mem_image.mp hm; exact G.off_rays _ hB
  · intro v x reg
    let z := edgeCoords p q 0 1 (v,x)
    have char (k : ℤ) : fourier k (z false)=fourier (p*k) x := by simp [z,edgeCoords,fourier_apply,smul_smul,mul_comm k p]
    have second : fourier 1 (z true)=fourier q x*fourier 1 v := by simp [z,edgeCoords,fourier_apply,AddCircle.toCircle_add,Circle.coe_mul]
    have den : 1-fourier 1 (z false)=1-fourier p x := by rw [char,mul_one]
    rw [nc] at reg ⊢
    have split := Strip.with_extra G ha hb z (den ▸ reg)
    rw [char,char,second,den] at split
    have sum : (∑ B ∈ G.extra,faceWave B z)=fourier l x*Strip.rowSum rows v := by
      dsimp only [Strip.rowSum,rows]; rw [sum_image,mul_sum]
      · apply sum_congr rfl; intro B hB
        rw [faceWave_edgeCoords,extra B hB]; simp [level]
      · intro B hB C hC same; exact (G.nonwide_extra_row nw hC).2.2 B hB same
    rw [sum] at split
    change G.eval z=_; rw [split]
    have left : fourier l x*(fourier 1 x)^i=fourier (p*a) x := by
      rw [← character_nat,← fourier_add]; congr 2; omega
    have right : fourier l x*(fourier 1 x)^j=fourier (p*b) x*fourier q x := by
      rw [← character_nat,← fourier_add,← fourier_add]; congr 2; omega
    have pow : (fourier 1 x)^p.toNat=fourier p x := by rw [← character_nat,nc]
    simp only [Strip.numerator,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,pow]
    field_simp [reg]; linear_combination -left+fourier 1 v*right

end Littlewood.Diagrams
