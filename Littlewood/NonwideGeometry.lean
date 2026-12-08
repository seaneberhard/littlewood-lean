module

public import Littlewood.DiagramExposedEdge
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! The width-one strip in the nonwide case of Lemma 4.16. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Pointwise Classical
namespace Littlewood.Diagrams

private theorem row_ends (G : Diagram) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    ∃ l r : ℤ,l ≤ A.1 ∧ A.1 ≤ r ∧ (l,A.2) ∈ G.jumps ∧ (r+1,A.2) ∈ G.jumps ∧
      ∀ b ∈ G.extra,b.2=A.2 → l ≤ b.1 ∧ b.1 ≤ r := by
  let S := G.extra.filter fun b => b.2=A.2
  have ne : S.Nonempty := ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  obtain ⟨L,hL,minimal⟩ := S.exists_min_image Prod.fst ne
  obtain ⟨R,hR,maximal⟩ := S.exists_max_image Prod.fst ne
  obtain ⟨lm,ly⟩ := mem_filter.mp hL; obtain ⟨rm,ry⟩ := mem_filter.mp hR
  obtain ⟨m0,m1⟩ := G.off_rays _ hA
  have memL : (L.1,A.2) ∈ G.extra := by simpa only [← ly,Prod.eta] using lm
  have memR : (R.1,A.2) ∈ G.extra := by simpa only [← ry,Prod.eta] using rm
  have prev : (L.1-1,A.2) ∉ G.extra := fun h => by
    have b := minimal _ (mem_filter.mpr ⟨h,rfl⟩); dsimp at b; omega
  have next : (R.1+1,A.2) ∉ G.extra := fun h => by
    have b := maximal _ (mem_filter.mpr ⟨h,rfl⟩); dsimp at b; omega
  refine ⟨L.1,R.1,minimal _ (mem_filter.mpr ⟨hA,rfl⟩),maximal _ (mem_filter.mpr ⟨hA,rfl⟩),?_,?_,?_⟩
  · exact (G.mem_jumps ..).mpr (by simp [Diagram.rowValue,m0,m1,memL,prev])
  · exact (G.mem_jumps ..).mpr (by simp [Diagram.rowValue,m0,m1,memR,next])
  · intro b hb eq; exact ⟨minimal _ (mem_filter.mpr ⟨hb,eq⟩),maximal _ (mem_filter.mpr ⟨hb,eq⟩)⟩

private def realSite (A : ℤ×ℤ) : ℝ×ℝ := ((A.1:ℝ),(A.2:ℝ))

private theorem support_mem (G : Diagram) {A : ℤ×ℤ} (h : A ∈ G.jumps) : realSite A ∈ G.jumpSupport :=
  ⟨A.1,A.2,(G.mem_jumps ..).mp h,rfl⟩

private theorem newton_interior (G : Diagram) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    (interior G.newtonPolygon).Nonempty := by
  obtain ⟨l,r,la,ar,lm,rm,_⟩ := row_ends G hA
  obtain ⟨k,hk⟩ := G.α.first_jump
  have at0 : ((k:ℝ),0) ∈ G.jumpSupport := ⟨k,0,by simpa [Diagram.rowValue] using hk,by simp⟩
  change (interior (convexHull ℝ G.jumpSupport)).Nonempty
  apply triangle_interior (a := (l:ℝ)) (b := ((r+1:ℤ):ℝ)) (y := (A.2:ℝ))
    (show ((l:ℝ),(A.2:ℝ)) ∈ G.jumpSupport from support_mem G lm)
    (show (((r+1:ℤ):ℝ),(A.2:ℝ)) ∈ G.jumpSupport from support_mem G rm) at0
    (by exact_mod_cast (by omega : l ≠ r+1)) (by exact_mod_cast (G.off_rays _ hA).1)

/-- A nonzero extra row has precisely one monomial and its two adjacent jumps. -/
theorem Diagram.nonwide_extra_row (G : Diagram) (nw : ¬G.Wide) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    A ∈ G.jumps ∧ (A.1+1,A.2) ∈ G.jumps ∧ ∀ B ∈ G.extra,B.2=A.2 → B=A := by
  obtain ⟨l,r,la,ar,lm,rm,enclose⟩ := row_ends G hA
  have eq : r=l := by
    by_contra ne
    apply nw
    refine ⟨newton_interior G hA,l,r+1,A.2,?_,?_⟩
    · exact_mod_cast (by omega : 1<(r+1)-l)
    · have seg := (convex_convexHull ℝ G.jumpSupport).segment_subset
        (subset_convexHull ℝ _ (support_mem G lm)) (subset_convexHull ℝ _ (support_mem G rm))
      simpa only [Diagram.newtonPolygon,realSite,Int.cast_add,Int.cast_one] using seg
  have lx : l=A.1 := by omega
  refine ⟨by simpa only [lx,Prod.eta] using lm,by simpa only [eq,lx] using rm,?_⟩
  intro B hb same; apply Prod.ext _ same
  obtain ⟨l,r⟩ := enclose B hb same; omega

private theorem supporting_functional (G : Diagram) (nw : ¬G.Wide) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    ∃ f : StrongDual ℝ (ℝ×ℝ), 0<f (1,0) ∧
      ∀ x ∈ G.newtonPolygon,∀ y ∈ G.newtonPolygon,f x ≤ f y+f (1,0) := by
  let K := G.newtonPolygon
  let e : ℝ×ℝ := (1,0)
  have hc : Convex ℝ K := convex_convexHull ..; have hi := newton_interior G hA
  have sep : Disjoint (interior K) (e +ᵥ K) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y,hy,rfl⟩
    obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let z : ℝ×ℝ := (y.1+1+r/2,y.2)
    have adj : z ∈ K := by
      apply ball
      change dist (y.1+1+r/2,y.2) (1+y.1,0+y.2)<r
      rw [zero_add,dist_prod_same_right,Real.dist_eq,show y.1+1+r/2-(1+y.1)=r/2 by ring,abs_of_pos (by positivity)]
      linarith only [rp]
    apply nw
    exact ⟨hi,y.1,z.1,y.2,by dsimp [z]; linarith only [rp],hc.segment_subset hy adj⟩
  obtain ⟨f,u,left,right⟩ := geometric_hahn_banach_open hc.interior isOpen_interior (hc.vadd e) sep
  have upper (x) (hx : x ∈ K) : f x ≤ u := by
    apply closure_minimal (fun a ha => (left a ha).le) (isClosed_le f.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure hx
  have lower (y) (hy : y ∈ K) : u ≤ f e+f y := by
    simpa only [vadd_eq_add,map_add] using right (e +ᵥ y) (vadd_mem_vadd_set hy)
  obtain ⟨x,hx⟩ := hi
  exact ⟨f,by have h := lower x (interior_subset hx); have l := left x hx; change 0<f e; linarith only [h,l],
    fun a ha b hb => by have l := upper a ha; have r := lower b hb; change f a ≤ f b+f e; linarith only [l,r]⟩

/-- All jumps lie in a parallel strip of horizontal width one. Its lower
boundary contains the left jump of every extra monomial. -/
theorem Diagram.nonwide_real_strip (G : Diagram) (nw : ¬G.Wide) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    ∃ s : ℝ,(∀ B ∈ G.jumps,0 ≤ (B.1-A.1:ℝ)+s*(B.2-A.2) ∧ (B.1-A.1:ℝ)+s*(B.2-A.2) ≤ 1) ∧
      ∀ B ∈ G.extra,(B.1-A.1:ℝ)+s*(B.2-A.2)=0 := by
  obtain ⟨f,hp,ub⟩ := supporting_functional G nw hA
  let a := f (1,0); let b := f (0,1)
  have linear (B : ℤ×ℤ) : f (realSite B)=(B.1:ℝ)*a+(B.2:ℝ)*b := by
    have id : realSite B=(B.1:ℝ) • ((1,0):ℝ×ℝ)+(B.2:ℝ) • ((0,1):ℝ×ℝ) := by ext <;> simp [realSite]
    rw [id,map_add,map_smul,map_smul]; rfl
  have inc {B : ℤ×ℤ} (hB : B ∈ G.jumps) : realSite B ∈ G.newtonPolygon := subset_convexHull ℝ _ (support_mem G hB)
  have bound {X B : ℤ×ℤ} (hX : X ∈ G.extra) (hB : B ∈ G.jumps) :
      0 ≤ (B.1-X.1:ℝ)+b/a*(B.2-X.2) ∧ (B.1-X.1:ℝ)+b/a*(B.2-X.2) ≤ 1 := by
    obtain ⟨l,r,_⟩ := G.nonwide_extra_row nw hX
    have lower := ub _ (inc r) _ (inc hB)
    have upper := ub _ (inc hB) _ (inc l)
    simp only [linear,Int.cast_add,Int.cast_one] at lower upper
    change 0<a at hp
    change _ ≤ _+a at lower upper
    constructor <;> field_simp [hp] <;> linarith only [lower,upper]
  refine ⟨b/a,fun B hB => bound hA hB,?_⟩
  intro B hB
  have fwd := (bound hA (G.nonwide_extra_row nw hB).1).1
  have rev := (bound hB (G.nonwide_extra_row nw hA).1).1
  linarith only [fwd,rev]

private def lowerSlope (x y : ℚ) := if 0<y then -x/y else (1-x)/y
private def upperSlope (x y : ℚ) := if 0<y then (1-x)/y else -x/y

private theorem slope_interval {x y : ℚ} (yn : y ≠ 0) (s : ℝ) :
    (0 ≤ (x:ℝ)+s*y ∧ (x:ℝ)+s*y ≤ 1) ↔ (lowerSlope x y:ℝ) ≤ s ∧ s ≤ (upperSlope x y:ℝ) := by
  rcases lt_or_gt_of_ne yn with neg|pos
  · have hp : ¬0<y := not_lt.mpr neg.le
    have yr : (y:ℝ)<0 := by exact_mod_cast neg
    simp only [lowerSlope,upperSlope,if_neg hp,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_neg]
    rw [div_le_iff_of_neg yr,le_div_iff_of_neg yr]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  · have yr : 0<(y:ℝ) := by exact_mod_cast pos
    simp only [lowerSlope,upperSlope,if_pos pos,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_neg]
    rw [div_le_iff₀ yr,le_div_iff₀ yr]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

/-- A primitive integer normal and the width-one strip of Lemma 4.16.
Every extra site lies on the lower supporting line. -/
theorem Diagram.nonwide_strip_contact (G : Diagram) (nw : ¬G.Wide) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    ∃ p q j : ℤ,0<p ∧ Int.gcd p q=1 ∧
      (∀ B ∈ G.jumps,j ≤ level p q B.1 B.2 ∧ level p q B.1 B.2 ≤ j+p) ∧
      (∀ B ∈ G.extra,level p q B.1 B.2=j) ∧
      ∃ C ∈ G.jumps,C.2 ≠ A.2 ∧ (level p q C.1 C.2=j ∨ level p q C.1 C.2=j+p) := by
  obtain ⟨s,strip,_⟩ := G.nonwide_real_strip nw hA
  let dx (B : ℤ×ℤ) : ℚ := B.1-A.1
  let dy (B : ℤ×ℤ) : ℚ := B.2-A.2
  let S := G.jumps.filter fun B => dy B ≠ 0
  have band {B} (h : B ∈ G.jumps) : 0 ≤ (dx B:ℝ)+s*(dy B:ℝ) ∧ (dx B:ℝ)+s*(dy B:ℝ) ≤ 1 := by
    simpa only [dx,dy,Rat.cast_sub,Rat.cast_intCast] using strip B h
  have bounds {B} (h : B ∈ S) := (slope_interval (mem_filter.mp h).2 s).mp (band (mem_filter.mp h).1)
  obtain ⟨k,hk⟩ := G.α.first_jump
  have row : (k,0) ∈ G.jumps := (G.mem_jumps ..).mpr (by simpa [Diagram.rowValue] using hk)
  have ne : S.Nonempty := ⟨(k,0),mem_filter.mpr ⟨row,by
    have y := (G.off_rays _ hA).1
    dsimp [dy]; exact_mod_cast (by omega : (0:ℤ)-A.2 ≠ 0)⟩⟩
  obtain ⟨C,cS,maximal⟩ := S.exists_max_image (fun B => lowerSlope (dx B) (dy B)) ne
  let r := lowerSlope (dx C) (dy C)
  have br {B} (hB : B ∈ G.jumps) : 0 ≤ dx B+r*dy B ∧ dx B+r*dy B ≤ 1 := by
    by_cases z : dy B=0
    · have h := band hB
      simp only [z,Rat.cast_zero,mul_zero,add_zero] at h ⊢; exact_mod_cast h
    · have bs : B ∈ S := mem_filter.mpr ⟨hB,z⟩
      have l : (lowerSlope (dx B) (dy B):ℝ) ≤ (r:ℝ) := by exact_mod_cast maximal B bs
      have u : (r:ℝ) ≤ (upperSlope (dx B) (dy B):ℝ) := (bounds cS).1.trans (bounds bs).2
      exact_mod_cast (slope_interval z (r:ℝ)).mpr ⟨l,u⟩
  let p : ℤ := r.den
  let q := r.num
  let j := level p q A.1 A.2
  have pp : 0<p := by dsimp only [p]; exact_mod_cast r.den_pos
  have mult (B : ℤ×ℤ) : ((level p q B.1 B.2-j:ℤ):ℚ)=(r.den:ℚ)*(dx B+r*dy B) := by
    dsimp [level,j,p,q,dx,dy]; push_cast
    rw [mul_add,← mul_assoc,Rat.den_mul_eq_num]; ring
  have ub {B} (hB : B ∈ G.jumps) : j ≤ level p q B.1 B.2 ∧ level p q B.1 B.2 ≤ j+p := by
    obtain ⟨l,u⟩ := br hB
    have d : 0 ≤ (r.den:ℚ) := by positivity
    have l' := mul_nonneg d l; have u' := mul_le_mul_of_nonneg_left u d
    rw [← mult] at l' u'; rw [mul_one] at u'
    have lo : 0 ≤ level p q B.1 B.2-j := by exact_mod_cast l'
    have hi : level p q B.1 B.2-j ≤ p := by exact_mod_cast u'
    omega
  refine ⟨p,q,j,pp,?_,fun B hB => ub hB,?_,?_⟩
  · change Nat.gcd (Int.natAbs (r.den:ℤ)) r.num.natAbs=1
    rw [Int.natAbs_natCast]; exact r.reduced.symm.gcd_eq_one
  · intro B hB
    obtain ⟨l,r',_⟩ := G.nonwide_extra_row nw hB
    have low := (ub l).1; have high := (ub r').2
    dsimp [level] at low high ⊢; linarith only [low,high]
  · obtain ⟨cj,dyne⟩ := mem_filter.mp cS
    refine ⟨C,cj,fun e => dyne (by simp [dy,e]),?_⟩
    have m := mult C
    by_cases h : 0<dy C
    · have hit : dx C+r*dy C=0 := by dsimp only [r,lowerSlope]; rw [if_pos h,div_mul_cancel₀ _ dyne]; ring
      rw [hit,mul_zero] at m
      left; exact sub_eq_zero.mp (by exact_mod_cast m)
    · have hit : dx C+r*dy C=1 := by dsimp only [r,lowerSlope]; rw [if_neg h,div_mul_cancel₀ _ dyne]; ring
      rw [hit,mul_one] at m
      have eq : level p q C.1 C.2-j=p := by exact_mod_cast m
      right; omega

/-- A primitive integer normal and the width-one strip of Lemma 4.16.
Every extra site lies on the lower supporting line. -/
theorem Diagram.nonwide_strip (G : Diagram) (nw : ¬G.Wide) {A : ℤ×ℤ} (hA : A ∈ G.extra) :
    ∃ p q j : ℤ,0<p ∧ Int.gcd p q=1 ∧
      (∀ B ∈ G.jumps,j ≤ level p q B.1 B.2 ∧ level p q B.1 B.2 ≤ j+p) ∧
      ∀ B ∈ G.extra,level p q B.1 B.2=j := by
  obtain ⟨p,q,j,pp,gcd,strip,extra,_⟩ := G.nonwide_strip_contact nw hA
  exact ⟨p,q,j,pp,gcd,strip,extra⟩

end Littlewood.Diagrams
