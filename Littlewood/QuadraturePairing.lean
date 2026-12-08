module

public import Littlewood.AnnularQuadrature
public import Littlewood.QuadratureNodes

@[expose] public section

/-! The sixteen complex roots are paired into the eight squared-chord
nodes used for the numerical certificate. -/
noncomputable section
open Real Finset
namespace Littlewood.Diagrams

private def angle (j : Fin 8) : ℝ := (2*(j.val:ℝ)+1)*π/16
private def signedAngle (j : Fin 8 × Bool) : ℝ := if j.2 then angle j.1 else -angle j.1
private def node (j : Fin 8 × Bool) : ℂ := Complex.exp ((signedAngle j : ℂ)*Complex.I)

private theorem angle_range (j : Fin 8) : 0<angle j ∧ angle j<π := by
  have h : (j.val:ℝ) ≤ 7 := by exact_mod_cast (by omega : j.val ≤ 7)
  dsimp only [angle]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le,pi_pos]

private theorem node_inj : Function.Injective node := by
  intro i j eq
  have im (i : Fin 8 × Bool) : ((signedAngle i:ℂ)*Complex.I).im=signedAngle i := by simp [Complex.mul_im]
  have bound (i : Fin 8 × Bool) : -π < signedAngle i ∧ signedAngle i ≤ π := by
    have h := angle_range i.1; dsimp [signedAngle]; split <;> constructor <;> linarith [pi_pos]
  have cmp := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [im]; exact (bound i).1) (by rw [im]; exact (bound i).2)
    (by rw [im]; exact (bound j).1) (by rw [im]; exact (bound j).2)
  have sign := congrArg Complex.im (cmp eq); simp only [im] at sign
  rcases i with ⟨i,b⟩; rcases j with ⟨j,c⟩
  have hi := (angle_range i).1; have hj := (angle_range j).1
  have unique (e : angle i=angle j) : i=j := by
    apply Fin.ext
    have val : (i.val:ℝ)=j.val := by
      dsimp only [angle] at e; have a := mul_right_cancel₀ pi_ne_zero (div_left_inj' (by norm_num : (16:ℝ)≠0) |>.mp e)
      linarith only [a]
    exact_mod_cast val
  cases b <;> cases c <;> simp [signedAngle] at sign ⊢ <;> first | exact unique sign | linarith only [hi,hj,sign]

private theorem node_root (j : Fin 8 × Bool) : node j ∈ quadraturePoints := by
  apply (Polynomial.mem_nthRoots (by decide : 0<16)).mpr
  have phase : Complex.exp ((angle j.1:ℂ)*Complex.I)^16= -1 := by
    rw [← Complex.exp_nat_mul]
    have eq : (16:ℂ)*((angle j.1:ℂ)*Complex.I)=(j.1.val:ℂ)*(2*π*Complex.I)+π*Complex.I := by dsimp [angle]; push_cast; ring
    rw [show ((16:ℕ):ℂ)=(16:ℂ) by norm_num,eq,Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I,one_pow,one_mul]
  cases hb : j.2
  · simp only [node,signedAngle,hb,Bool.false_eq_true,if_false,Complex.ofReal_neg,neg_mul,Complex.exp_neg,inv_pow,phase,inv_neg,inv_one]
  · simpa [node,signedAngle,hb] using phase

private theorem nodes_exact : quadraturePoints=(univ : Finset (Fin 8 × Bool)).val.map node := by
  symm; apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Multiset.Nodup.map node_inj univ.nodup)).mpr
    intro x hx; obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx; exact node_root i
  · rw [nodes_card,Multiset.card_map]; decide

private theorem chord_at_node (j : Fin 8 × Bool) : ‖1-node j‖^2=chordNodeSq j.1 := by
  let a := signedAngle j/2
  have eq : (signedAngle j:ℂ)*Complex.I= -((-a:ℝ):ℂ)*Complex.I + -((-a:ℝ):ℂ)*Complex.I := by dsimp [a]; push_cast; ring
  rw [node,eq,chord_formula,sin_neg,abs_neg,mul_pow,sq_abs,chordNodeSq,mul_pow]
  have half : angle j.1/2=(((2*j.1.val+1:ℕ):ℝ)*π/32) := by dsimp [angle]; push_cast; ring
  dsimp [a,signedAngle]; cases j.2 <;> simp [neg_div,sin_neg,half]

theorem paired_node_sum (h : ℝ → ℝ) :
    (quadraturePoints.map fun z => h (‖1-z‖^2)).sum = 2*∑ j : Fin 8,h (chordNodeSq j) := by
  rw [nodes_exact,Multiset.map_map]
  change (∑ j : Fin 8 × Bool,h (‖1-node j‖^2))=_
  simp_rw [chord_at_node]; rw [Fintype.sum_prod_type]; simp [Fintype.sum_bool,← sum_add_distrib,two_mul]

end Littlewood.Diagrams
