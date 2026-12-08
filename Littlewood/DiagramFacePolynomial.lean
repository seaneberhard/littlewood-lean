module

public import Littlewood.DiagramExposedEdge

@[expose] public section

/-! The Laurent-polynomial identity for the auxiliary diagram in
Proposition 4.13(a). Both faces use the actual faceJump coefficients of
(1-z)G. The upper face is translated one lattice step to the left. -/
noncomputable section
open Finset UnitAddTorus
open scoped Classical
namespace Littlewood.Diagrams

def faceWave (a : ℤ×ℤ) (x : UnitAddTorus Bool) : ℂ := mFourier (exponent a) x

def faceJump (G : Diagram) (a : ℤ×ℤ) : ℤ := G.rowValue a.1 a.2-G.rowValue (a.1-1) a.2

def faceCoeff (G : Diagram) (p q h : ℤ) (a : ℤ×ℤ) : ℤ :=
  if level p q a.1 a.2=h then faceJump G a else 0

def Diagram.facePolynomial (G : Diagram) (p q h : ℤ) (x : UnitAddTorus Bool) : ℂ :=
  ∑ a ∈ G.jumps,(faceCoeff G p q h a:ℂ)*faceWave a x

private def back (a : ℤ×ℤ) : ℤ×ℤ := (a.1-1,a.2)
private def next (a : ℤ×ℤ) : ℤ×ℤ := (a.1+1,a.2)

private theorem away (G : Diagram) (p q h : ℤ) (a : ℤ×ℤ) (ha : a∉G.jumps) :
    faceCoeff G p q h a=0 := by
  have e := not_not.mp (fun n => ha ((G.mem_jumps a.1 a.2).mpr n))
  simp [faceCoeff,faceJump,e]

private theorem row_baseline (G : Diagram) (a : ℤ×ℤ) :
    G.rowValue a.1 a.2-baselineRow a.1 a.2=
      if a ∈ G.sites then (if insideCore a.1 a.2 then -1 else 1) else 0 := by
  rcases a with ⟨k,m⟩
  change G.rowValue k m-baselineRow k m=_
  rw [← G.sites_rowValue,sitesDiagram_row,add_sub_cancel_left]

private theorem eval_on (G : Diagram) {U : Finset (ℤ×ℤ)} (hU : G.sites ⊆ U) (x : UnitAddTorus Bool) :
    G.eval x=intervalModel x+∑ a ∈ U,((G.rowValue a.1 a.2-baselineRow a.1 a.2:ℤ):ℂ)*faceWave a x := by
  unfold Diagram.eval; congr 1
  rw [← sum_subset hU (fun i _ ni => by rw [row_baseline,if_neg ni]; simp)]
  simp only [sitePolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl; intro i hi
  rw [row_baseline,if_pos hi]; unfold faceWave; split <;> simp

private theorem back_wave (a : ℤ×ℤ) (x : UnitAddTorus Bool) :
    faceWave (back a) x=fourier (-1) (x false)*faceWave a x := by
  simp only [faceWave,back,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool,exponent,Bool.false_eq_true,if_true,if_false,sub_eq_add_neg,fourier_add]
  ring


/-- Clearing the pole gives a finite Fourier sum. Its coefficients are the
horizontal differences of consecutive entries of the diagram. -/
theorem Diagram.jump_sum (G : Diagram) (x : UnitAddTorus Bool) (regular : 1-fourier 1 (x false) ≠ 0) :
    ∑ a ∈ G.jumps, (faceJump G a : ℂ)*faceWave a x =
      (1-fourier 1 (x false))*G.eval x := by
  let U := jumpCandidates G
  let d (a : ℤ×ℤ) : ℂ := (G.rowValue a.1 a.2-baselineRow a.1 a.2 : ℤ)
  have sites : G.sites ⊆ U := fun _ h => mem_union_left _ (mem_union_right _ h)
  have shifted : G.sites.image next ⊆ U := fun _ h => mem_union_right _ h
  have absent (a) (ha : a ∉ G.sites) : d a=0 := by simp [d,row_baseline,ha]
  have jumps : G.jumps ⊆ U := filter_subset _ _
  have extendSum : ∑ a ∈ G.jumps, (faceJump G a : ℂ)*faceWave a x =
      ∑ a ∈ U, (faceJump G a : ℂ)*faceWave a x := by
    apply sum_subset jumps
    intro a _ ha
    have e := not_ne_iff.mp (mt (G.mem_jumps a.1 a.2).mpr ha)
    simp [faceJump,e]
  have translate : ∑ a ∈ U, d (back a)*faceWave a x =
      fourier 1 (x false)* ∑ a ∈ U, d a*faceWave a x := by
    rw [← sum_subset shifted (fun a _ ha => by
      have n : back a ∉ G.sites := fun h => ha (mem_image.mpr ⟨back a,h,by simp [next,back]⟩)
      rw [absent _ n,zero_mul])]
    rw [← sum_subset sites (fun a _ ha => by rw [absent _ ha,zero_mul])]
    rw [sum_image (fun a _ b _ h => by simpa [back,next] using congrArg back h),mul_sum]
    apply sum_congr rfl; intro a _
    rw [show back (next a)=a by simp [back,next]]
    simp only [faceWave,next,mFourier,ContinuousMap.coe_mk,Fintype.prod_bool,exponent,
      Bool.false_eq_true,if_true,if_false,fourier_add]
    ring
  let b (a : ℤ×ℤ) : ℂ := (if a=(0,0) then 1 else 0) - (if a=(0,1) then 1 else 0)
  have base (a : ℤ×ℤ) : ((baselineRow a.1 a.2-baselineRow (a.1-1) a.2 : ℤ) : ℂ)=b a := by
    rcases a with ⟨k,m⟩
    by_cases hk : k=0
    · subst k; by_cases h0 : m=0 <;> by_cases h1 : m=1 <;> simp [b,baselineRow,h0,h1]
    · have e : 0 ≤ k ↔ 0 ≤ k-1 := by omega
      simp [b,baselineRow,hk,e]
  have expand (a : ℤ×ℤ) : (faceJump G a : ℂ) = b a + d a - d (back a) := by
    rw [← base]; dsimp [faceJump,d,back]; push_cast; ring
  have h0 : ((0,0) : ℤ×ℤ) ∈ U := by simp [U,jumpCandidates]
  have h1 : ((0,1) : ℤ×ℤ) ∈ U := by simp [U,jumpCandidates]
  have baseline : ∑ a ∈ U, b a*faceWave a x = 1-fourier 1 (x true) := by
    simp only [b,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
    rw [sum_ite_eq' _ _ _,sum_ite_eq' _ _ _,if_pos h0,if_pos h1]
    simp [faceWave,mFourier,Fintype.prod_bool,exponent,fourier_zero]
  have eval := eval_on G sites x
  change G.eval x=intervalModel x+∑ a ∈ U, d a*faceWave a x at eval
  rw [extendSum]; simp_rw [expand,sub_mul,add_mul]
  rw [sum_sub_distrib,sum_add_distrib,baseline,translate,eval]
  unfold intervalModel
  field_simp
  ring

theorem Diagram.edgeTransfer_eval (G : Diagram) {p q lo hi : ℤ} (width : p<hi-lo) (x : UnitAddTorus Bool) :
    (G.edgeTransfer p q lo hi).eval x=G.eval x-G.facePolynomial p q lo x+
      fourier (-1) (x false)*G.facePolynomial p q hi x := by
  let H := G.edgeTransfer p q lo hi
  let U := (H.sites ∪ G.sites) ∪ (G.jumps ∪ G.jumps.image back)
  have hH : H.sites ⊆ U := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hG : G.sites ⊆ U := fun _ h => mem_union_left _ (mem_union_right _ h)
  have hj : G.jumps ⊆ U := fun _ h => mem_union_right _ (mem_union_left _ h)
  have ht : G.jumps.image back ⊆ U := fun _ h => mem_union_right _ (mem_union_right _ h)
  have lower : G.facePolynomial p q lo x=∑ a ∈ U,(faceCoeff G p q lo a:ℂ)*faceWave a x :=
    sum_subset hj fun i _ ni => by rw [away G p q lo i ni]; simp
  have upper : fourier (-1) (x false)*G.facePolynomial p q hi x=∑ a ∈ U,(faceCoeff G p q hi (next a):ℂ)*faceWave a x := by
    rw [← sum_subset ht (fun i _ ni => by
      have n : next i ∉ G.jumps := fun h => ni (mem_image.mpr ⟨next i,h,by simp [next,back]⟩)
      rw [away G p q hi (next i) n]; simp)]
    rw [sum_image (fun a _ b _ h => by
      have e := congrArg next h; simpa [next,back] using e)]
    unfold Diagram.facePolynomial; rw [mul_sum]
    apply sum_congr rfl; intro a _
    rw [back_wave,show next (back a)=a by simp [next,back]]; ring
  change H.eval x=_
  rw [eval_on H hH,eval_on G hG,lower,upper]
  rw [add_sub_assoc,add_assoc,← sum_sub_distrib,← sum_add_distrib]
  congr 1; apply sum_congr rfl; rintro ⟨k,m⟩ _
  change ((H.rowValue k m-baselineRow k m:ℤ):ℂ)*_ = _
  have cf := G.edgeTransfer_formula (q := q) width k m
  change H.rowValue k m=_ at cf
  rw [cf]; dsimp [faceCoeff,faceJump,next]
  simp only [add_sub_cancel_right]; split_ifs <;> push_cast <;> ring

end Littlewood.Diagrams
