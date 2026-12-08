module

public import Littlewood.DiagramEdgeTransfer

@[expose] public section

/-! The supporting nonhorizontal edge used in Proposition 4.13.
Choose the rightmost bottom point and the largest slope to a point
above it. Clearing denominators and dividing by the gcd yields a
primitive normal. The horizontal width forces the two required
supporting lines to be more than one column apart. -/
noncomputable section
open Finset Set
open scoped Classical
namespace Littlewood.Diagrams

def jumpCandidates (G : Diagram) : Finset (ℤ×ℤ) :=
  { (0,0),(0,1) } ∪ G.sites ∪ G.sites.image (fun v => (v.1+1,v.2))

def Diagram.jumps (G : Diagram) : Finset (ℤ×ℤ) :=
  (jumpCandidates G).filter (fun v => G.rowValue v.1 v.2 ≠ G.rowValue (v.1-1) v.2)

theorem Diagram.mem_jumps (G : Diagram) (k m : ℤ) :
    (k,m) ∈ G.jumps ↔ G.rowValue k m ≠ G.rowValue (k-1) m := by
  rw [Diagram.jumps,mem_filter,and_iff_right_iff_imp]; intro jump; by_contra h
  have no (a : ℤ) (ha : a=k ∨ a=k-1) : (a,m) ∉ G.sites := by
    intro mem; apply h; rcases ha with rfl|rfl
    · exact mem_union_left _ (mem_union_right _ mem)
    · exact mem_union_right _ (mem_image.mpr ⟨(k-1,m),mem,by simp⟩)
  have base (a : ℤ) (ha : a=k ∨ a=k-1) : G.rowValue a m=baselineRow a m := by
    rw [← G.sites_rowValue,sitesDiagram_row,if_neg (no a ha),add_zero]
  apply jump; rw [base k (Or.inl rfl),base (k-1) (Or.inr rfl)]
  by_cases hk : k=0
  · subst k
    have z : m≠0 := by intro eq; subst m; apply h; simp [jumpCandidates]
    have o : m≠1 := by intro eq; subst m; apply h; simp [jumpCandidates]
    simp [baselineRow,z,o]
  · have e : 0 ≤ k ↔ 0 ≤ k-1 := by omega
    simp only [baselineRow,e]

private theorem choose_edge (S : Finset (ℤ×ℤ)) (k j : ℤ) (h0 : (k,0) ∈ S) (h1 : (j,1) ∈ S) :
    ∃ p q : ℤ,0<p ∧ Int.gcd p q=1 ∧
      ∃ A ∈ S,∃ B ∈ S,A.2<B.2 ∧ level p q A.1 A.2=level p q B.1 B.2 ∧
        ∀ x ∈ S,level p q x.1 x.2 ≤ level p q A.1 A.2 := by
  obtain ⟨v,hv,bot⟩ := S.exists_min_image Prod.snd ⟨_,h0⟩
  let T := S.filter fun x => x.2=v.2
  have vt : v ∈ T := mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨A,hA,right⟩ := T.exists_max_image Prod.fst ⟨v,vt⟩
  obtain ⟨As,Av⟩ := mem_filter.mp hA
  let U := S.filter fun x => A.2<x.2
  have none : (j,1) ∈ U := mem_filter.mpr ⟨h1,by have h := bot _ h0; change v.2 ≤ 0 at h; rw [Av]; exact lt_of_le_of_lt h zero_lt_one⟩
  let slope (x : ℤ×ℤ) : ℚ := ((x.1-A.1:ℤ):ℚ)/((x.2-A.2:ℤ):ℚ)
  obtain ⟨B,hB,maximal⟩ := U.exists_max_image slope ⟨_,none⟩
  obtain ⟨Bs,up⟩ := mem_filter.mp hB
  let a := B.2-A.2
  let b := A.1-B.1
  have ap : 0<a := sub_pos.mpr up
  have pos := Int.gcd_pos_of_ne_zero_left b ap.ne'
  obtain ⟨p,q,coprime,pa,qb⟩ := Int.exists_gcd_one pos
  have gpos : (0:ℤ) < Int.gcd a b := by exact_mod_cast pos
  have pp : 0<p := pos_of_mul_pos_left (pa ▸ ap) gpos.le
  have bound (x : ℤ×ℤ) (hx : x∈S) : level a b x.1 x.2 ≤ level a b A.1 A.2 := by
    have above := bot x hx
    by_cases h : x.2=A.2
    · have xx := right x (mem_filter.mpr ⟨hx,h.trans Av⟩)
      unfold level; rw [h]; exact add_le_add_left (mul_le_mul_of_nonneg_left xx ap.le) _
    · have xp : A.2<x.2 := by omega
      have c := maximal x (mem_filter.mpr ⟨hx,xp⟩)
      have r := (div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr xp : (0:ℚ)<((x.2-A.2:ℤ):ℚ))
        (by exact_mod_cast ap : (0:ℚ)<((B.2-A.2:ℤ):ℚ))).mp c
      have i : (x.1-A.1)*(B.2-A.2) ≤ (B.1-A.1)*(x.2-A.2) := by exact_mod_cast r
      unfold level a b; linarith only [i]
  have factor (x : ℤ×ℤ) : level a b x.1 x.2=level p q x.1 x.2*Int.gcd a b := by
    unfold level; linear_combination x.1*pa+x.2*qb
  have eq : level a b A.1 A.2=level a b B.1 B.2 := by unfold level a b; ring
  rw [factor,factor] at eq
  refine ⟨p,q,pp,coprime,A,As,B,Bs,up,mul_right_cancel₀ gpos.ne' eq,?_⟩
  intro x hx; have h := bound x hx; rw [factor,factor] at h; exact le_of_mul_le_mul_right h gpos

/-- The primitive normal, two upper extreme terms, lower extreme and
strict width for the actual Newton polygon. -/
theorem Diagram.exposed_edge (G : Diagram) (wide : G.Wide) :
    ∃ p q lo hi : ℤ,0<p ∧ Int.gcd p q=1 ∧ p<hi-lo ∧
      (∀ x ∈ G.jumps,lo ≤ level p q x.1 x.2 ∧ level p q x.1 x.2 ≤ hi) ∧
      (∃ A ∈ G.jumps,∃ B ∈ G.jumps,A.2<B.2 ∧ level p q A.1 A.2=hi ∧ level p q B.1 B.2=hi) ∧
      (∃ C ∈ G.jumps,level p q C.1 C.2=lo) := by
  obtain ⟨k,hk⟩ := G.α.first_jump; obtain ⟨j,hj⟩ := G.β.first_jump
  have h0 : (k,0) ∈ G.jumps := (G.mem_jumps ..).mpr (by simpa [Diagram.rowValue] using hk)
  have h1 : (j,1) ∈ G.jumps := (G.mem_jumps ..).mpr (by simpa [Diagram.rowValue] using hj)
  obtain ⟨p,q,pp,gcd,A,ha,B,hb,ab,eq,upper⟩ := choose_edge _ _ _ h0 h1
  obtain ⟨C,hc,lower⟩ := G.jumps.exists_min_image (fun x => level p q x.1 x.2) ⟨_,h0⟩
  let lo := level p q C.1 C.2; let hi := level p q A.1 A.2
  let f (x : ℝ×ℝ) := (p:ℝ)*x.1+(q:ℝ)*x.2
  have lin : IsLinearMap ℝ f := by
    constructor
    · intro x y; dsimp [f]; ring
    · intro c x; dsimp [f]; ring
  have incl : G.newtonPolygon ⊆ {x | (lo:ℝ) ≤ f x} ∩ {x | f x ≤ (hi:ℝ)} := by
    apply convexHull_min _ ((convex_halfSpace_ge lin lo).inter (convex_halfSpace_le lin hi))
    rintro _ ⟨x,y,h,rfl⟩
    have mem := (G.mem_jumps x y).mpr h
    have low := lower (x,y) mem; have high := upper (x,y) mem
    change (lo:ℝ) ≤ (p:ℝ)*x+(q:ℝ)*y ∧ (p:ℝ)*x+(q:ℝ)*y ≤ (hi:ℝ)
    constructor <;> exact_mod_cast (by assumption : _)
  obtain ⟨u,v,y,uv,seg⟩ := wide.2
  have left := (incl (seg (left_mem_segment ℝ (u,y) (v,y)))).1
  have right := (incl (seg (right_mem_segment ℝ (u,y) (v,y)))).2
  change (lo:ℝ) ≤ (p:ℝ)*u+(q:ℝ)*y at left
  change (p:ℝ)*v+(q:ℝ)*y ≤ (hi:ℝ) at right
  have width : (p:ℝ)<(hi:ℝ)-(lo:ℝ) := by
    have h := mul_lt_mul_of_pos_left uv (show (0:ℝ)<p by exact_mod_cast pp); linarith only [left,right,h]
  exact ⟨p,q,lo,hi,pp,gcd,by exact_mod_cast width,fun x hx => ⟨lower x hx,upper x hx⟩,
    ⟨A,ha,B,hb,ab,rfl,eq.symm⟩,⟨C,hc,rfl⟩⟩

/-- A complementary Laurent coordinate separates the exponents on both
supporting lines. The determinant is exactly one. -/
theorem primitive_coordinates {p q : ℤ} (h : Int.gcd p q=1) :
    ∃ r s : ℤ,p*s-q*r=1 ∧
      Function.Injective (fun x : ℤ×ℤ => (level p q x.1 x.2,level r s x.1 x.2)) := by
  let r := -Int.gcdB p q
  let s := Int.gcdA p q
  have det : p*s-q*r=1 := by
    have e := Int.gcd_eq_gcd_ab p q; rw [h] at e; dsimp [r,s]; rw [mul_neg,sub_neg_eq_add]; exact e.symm
  refine ⟨r,s,det,?_⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have e₁ := congrArg Prod.fst eq; have e₂ := congrArg Prod.snd eq
  change p*x+q*y=p*u+q*v at e₁; change r*x+s*y=r*u+s*v at e₂
  apply Prod.ext
  · change x=u; linear_combination s*e₁-q*e₂-(x-u)*det
  · change y=v; linear_combination p*e₂-r*e₁-(y-v)*det

/-- Every nonzero coefficient on either supporting face is a unit in ℤ. -/
theorem Diagram.jump_unit (G : Diagram) {k m : ℤ} (h : (k,m) ∈ G.jumps) :
    G.rowValue k m-G.rowValue (k-1) m=1 ∨ G.rowValue k m-G.rowValue (k-1) m= -1 := by
  have neq := (G.mem_jumps ..).mp h
  have values (n : ℤ) : G.rowValue n m=0 ∨ G.rowValue n m=(if m=1 then -1 else 1) := by
    by_cases z : m=0
    · subst m; simp only [Diagram.rowValue,if_pos,Ray.rowValue]; split <;> simp
    by_cases o : m=1
    · subst m; simp only [Diagram.rowValue,one_ne_zero,if_false,if_pos,Ray.rowValue]; split <;> simp
    · simp [Diagram.rowValue,z,o]; exact em' _
  rcases values k with a|a <;> rcases values (k-1) with b|b <;> split_ifs at * <;> omega

end Littlewood.Diagrams
