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
