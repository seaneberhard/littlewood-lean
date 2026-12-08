module

public import Littlewood.DiagramEdgeMahler

@[expose] public section

/-! The two supporting polynomials in Proposition 4.13. Translation of
each tangential spectrum puts its lowest coefficient in degree zero. -/
noncomputable section
open Finset MeasureTheory Polynomial
open scoped Classical
namespace Littlewood.Diagrams

/-- A supporting line, with its tangential Fourier spectrum translated to degree zero. -/
structure SignedFace where
  poly : ℤ[X]
  constant_unit : poly.coeff 0=1 ∨ poly.coeff 0= -1
  units : ∀ k ∈ poly.support, poly.coeff k=1 ∨ poly.coeff k= -1

def SignedFace.value (P : SignedFace) (v : Torus) := (P.poly.map (Int.castRingHom ℂ)).eval (fourier 1 v)

theorem SignedFace.ae_nonzero (P : SignedFace) : ∀ᵐ v ∂torusHaar, P.value v ≠ 0 := by
  have nz : P.poly ≠ 0 := by
    intro e; rcases P.constant_unit with h|h <;> simp [e] at h
  exact (polynomial_log_mean _ (by simpa using (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective).ne nz)).1

private def faceSites (G : Diagram) (p q h : ℤ) := G.jumps.filter (fun a => level p q a.1 a.2=h)

private theorem face_sites_poly (G : Diagram) {p q r s h : ℤ}
    (inj : Function.Injective (fun a : ℤ×ℤ => (level p q a.1 a.2,level r s a.1 a.2)))
    (nonempty : (faceSites G p q h).Nonempty) :
    ∃ P : SignedFace, (∀ v, ‖G.edgeFace p q r s h v‖=‖P.value v‖) ∧
      P.poly.support.card=(faceSites G p q h).card := by
  let A := faceSites G p q h
  let t (a : ℤ×ℤ) := level r s a.1 a.2
  obtain ⟨b,hb,minimal⟩ := A.exists_min_image t nonempty
  let k (a : ℤ×ℤ) := (t a-t b).toNat
  have ki : Set.InjOn k A := by
    intro a ha c hc e
    have za := (mem_filter.mp ha).2
    have zc := (mem_filter.mp hc).2
    apply inj (Prod.ext (za.trans zc.symm) ?_)
    change t a=t c
    have l := minimal a ha; have l' := minimal c hc
    change (t a-t b).toNat=(t c-t b).toNat at e; omega
  let P : ℤ[X] := ∑ a ∈ A, Polynomial.monomial (k a) (faceJump G a)
  have cf (a) (ha : a ∈ A) : P.coeff (k a)=faceJump G a := by
    dsimp only [P]; rw [finsetSum_coeff,sum_eq_single a,coeff_monomial,Finsupp.single_eq_same]
    · intro c hc ne; simp [coeff_monomial,show k c ≠ k a from fun h => ne (ki hc ha h)]
    · simp [ha]
  have ext (i : ℕ) (hi : i ∉ A.image k) : P.coeff i=0 := by
    dsimp only [P]; rw [finsetSum_coeff]; apply sum_eq_zero; intro a ha
    simp [coeff_monomial,show k a ≠ i from fun e => hi (mem_image.mpr ⟨a,ha,e⟩)]
  have unit (a) (ha : a ∈ A) : faceJump G a=1 ∨ faceJump G a= -1 := G.jump_unit (mem_filter.mp ha).1
  have supp : P.support=A.image k := by
    ext i; rw [Polynomial.mem_support_iff]
    constructor
    · exact fun nz => by_contra fun no => nz (ext i no)
    · intro mem; obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
      rw [cf a ha]; rcases unit a ha with e|e <;> simp [e]
  have kb : k b=0 := by simp [k]
  let face : SignedFace := ⟨P,by rw [← kb,cf b hb]; exact unit b hb,by
    intro i hi; rw [supp] at hi; obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [cf a ha]; exact unit a ha⟩
  refine ⟨face,?_,supp ▸ card_image_of_injOn ki⟩
  intro v
  have raw : G.edgeFace p q r s h v = ∑ a ∈ A,(faceJump G a : ℂ)*fourier (t a) v := by
    simp only [Diagram.edgeFace,A,faceSites,sum_filter,faceCoeff,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,t]
  have eval : face.value v = ∑ a ∈ A,(faceJump G a : ℂ)*fourier 1 v ^ k a := by
    simp [SignedFace.value,face,P,Polynomial.map_sum,eval_finsetSum,eval_monomial]
  have phase : G.edgeFace p q r s h v=fourier (t b) v*face.value v := by
    rw [raw,eval,mul_sum]; apply sum_congr rfl; intro a ha
    have e : fourier (t b) v*fourier 1 v^k a=fourier (t a) v := by
      rw [← character_nat,Int.toNat_of_nonneg (sub_nonneg.mpr (minimal a ha)),← fourier_add]
      congr 2; omega
    rw [← e]; ring
  rw [phase,norm_mul,norm_character,one_mul]

/-- The comparison between a diagram, its two faces, and the auxiliary diagram,
uniformly in the squared scales and tangential weight. -/
def FaceComparison (G H : Diagram) (P Q : SignedFace) : Prop :=
  ∀ {T S : ℝ}, 0<T → 0 ≤ S → ∀ u : Torus → ℝ, Measurable u →
    (∀ᵐ v ∂torusHaar, 0 ≤ u v ∧ u v<1 ∧ 0<T-u v*S ∧
      u v*(T-u v*S+(‖P.value v‖+‖Q.value v‖)^2) ≤ T-u v*S) →
    geometricMean torusHaar (fun v => twoTerm (T-u v*S) ‖P.value v‖ ‖Q.value v‖)+
      geometricMean torusHaar u*H.regularizedMahler S ≤ G.regularizedMahler T

/-- For a wide diagram the same supporting faces work at every scale and
for every admissible weight. Both have unit coefficients and at least one
of them has at least two distinct terms. -/
theorem Diagram.wide_edge_comparison (G : Diagram) (wide : G.Wide) :
    ∃ (P Q : SignedFace) (H : Diagram), 2 ≤ Q.poly.support.card ∧ FaceComparison G H P Q := by
  obtain ⟨p,q,lo,hi,hp,gcd,width,bounds,⟨a,ha,b,hb,ab,ah,bh⟩,c,hc,ch⟩ := G.exposed_edge wide
  obtain ⟨r,s,det,inj⟩ := primitive_coordinates gcd
  have al : a ∈ faceSites G p q hi := mem_filter.mpr ⟨ha,ah⟩
  have bl : b ∈ faceSites G p q hi := mem_filter.mpr ⟨hb,bh⟩
  have card : 2 ≤ (faceSites G p q hi).card := (Finset.one_lt_card).mpr ⟨a,al,b,bl,fun e => ab.ne (congrArg Prod.snd e)⟩
  obtain ⟨P,pe,_⟩ := face_sites_poly G inj (show (faceSites G p q lo).Nonempty from ⟨c,mem_filter.mpr ⟨hc,ch⟩⟩)
  obtain ⟨Q,qe,qs⟩ := face_sites_poly G inj (show (faceSites G p q hi).Nonempty from ⟨a,al⟩)
  refine ⟨P,Q,G.edgeTransfer p q lo hi,qs ▸ card,?_⟩
  intro T S ht hs u um weight
  simpa only [pe,qe] using G.edge_mahler_estimate det hp width bounds ht hs u um (by simpa only [pe,qe] using weight)

end Littlewood.Diagrams
