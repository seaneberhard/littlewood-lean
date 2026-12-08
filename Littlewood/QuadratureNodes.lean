module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Rational enclosures for the squared chords at the eight nodes of (4.11).
Doubling the angle uses the polynomial x²−2 on twice the cosine. -/
noncomputable section
open Real
namespace Littlewood.Diagrams

def chordNodeSq (j : ℕ) : ℝ := (2*sin (((2*j+1:ℕ):ℝ)*π/32))^2

private def C (k q : ℕ) : ℝ := 2*cos ((k:ℝ)*π/q)

private theorem double_node (k q : ℕ) (hq : 0<q) : C k (2*q)^2=2+C k q := by
  have eq : (k:ℝ)*π/q=2*((k:ℝ)*π/(2*q)) := by field_simp
  simp only [C,Nat.cast_mul,Nat.cast_ofNat]
  rw [eq,cos_two_mul]; ring

private theorem mirror_node (k q : ℕ) (hk : k ≤ q) (hq : 0<q) : C (q-k) q= -C k q := by
  dsimp [C]; rw [Nat.cast_sub hk]
  have e : ((q:ℝ)-k)*π/q=π-(k:ℝ)*π/q := by field_simp
  rw [e,cos_pi_sub]; ring

private theorem lift_node {k q : ℕ} {lo hi L U : ℝ} (hq : 0<q) (hk : k ≤ q)
    (bounds : lo ≤ C k q ∧ C k q ≤ hi) (_hL : 0 ≤ L) (hU : 0 ≤ U)
    (lower : L^2 ≤ 2+lo) (upper : 2+hi ≤ U^2) : L ≤ C k (2*q) ∧ C k (2*q) ≤ U := by
  have pos : 0 ≤ C k (2*q) := by
    dsimp [C]; apply mul_nonneg (by norm_num)
    apply cos_nonneg_of_mem_Icc; constructor
    · exact (neg_nonpos.mpr pi_div_two_pos.le).trans (by positivity)
    · rw [Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
      have p := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ q) pi_pos.le; linarith
  have e := double_node k q hq
  exact ⟨by nlinarith only [e,lower,bounds.1,_hL,pos],by nlinarith only [e,upper,bounds.2,hU,pos]⟩

private theorem squared_node (j : ℕ) : chordNodeSq j=2-C (2*j+1) 16 := by
  dsimp only [chordNodeSq,C]
  have eq : ((2*j+1:ℕ):ℝ)*π/16=2*(((2*j+1:ℕ):ℝ)*π/32) := by ring
  norm_num only [Nat.cast_ofNat]; rw [eq,cos_two_mul]; nlinarith [sin_sq_add_cos_sq (((2*j+1:ℕ):ℝ)*π/32)]

def nodeLo : Fin 8 → ℝ := ![0.038428, 0.337059, 0.888858, 1.609818, 2.390179, 3.111139, 3.662938, 3.961569]
def nodeHi : Fin 8 → ℝ := ![0.038431, 0.337062, 0.888861, 1.609821, 2.390182, 3.111142, 3.662941, 3.961572]

theorem chord_node_bounds (j : Fin 8) : nodeLo j ≤ chordNodeSq j ∧ chordNodeSq j ≤ nodeHi j := by
  have C1_2 : (0:ℝ) ≤ C 1 2 ∧ C 1 2 ≤ 0 := by simp [C,cos_pi_div_two]
  have C1_4 : (1.41421348:ℝ) ≤ C 1 4 ∧ C 1 4 ≤ 1.41421365 :=
    lift_node (q := 2) (by decide) (by decide) C1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C3_4 : (-1.41421365:ℝ) ≤ C 3 4 ∧ C 3 4 ≤ -1.41421348 := by
    rw [show C 3 4= -C 1 4 from mirror_node 1 4 (by decide) (by decide)]; exact ⟨neg_le_neg C1_4.2,neg_le_neg C1_4.1⟩
  have C1_8 : (1.8477589:ℝ) ≤ C 1 8 ∧ C 1 8 ≤ 1.84775923 :=
    lift_node (q := 4) (by decide) (by decide) C1_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C3_8 : (0.7653667:ℝ) ≤ C 3 8 ∧ C 3 8 ≤ 0.76536703 :=
    lift_node (q := 4) (by decide) (by decide) C3_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C5_8 : (-0.76536703:ℝ) ≤ C 5 8 ∧ C 5 8 ≤ -0.7653667 := by
    rw [show C 5 8= -C 3 8 from mirror_node 3 8 (by decide) (by decide)]; exact ⟨neg_le_neg C3_8.2,neg_le_neg C3_8.1⟩
  have C7_8 : (-1.84775923:ℝ) ≤ C 7 8 ∧ C 7 8 ≤ -1.8477589 := by
    rw [show C 7 8= -C 1 8 from mirror_node 1 8 (by decide) (by decide)]; exact ⟨neg_le_neg C1_8.2,neg_le_neg C1_8.1⟩
  have C1_16 : (1.96157024:ℝ) ≤ C 1 16 ∧ C 1 16 ≤ 1.96157089 :=
    lift_node (q := 8) (by decide) (by decide) C1_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C3_16 : (1.6629389:ℝ) ≤ C 3 16 ∧ C 3 16 ≤ 1.66293955 :=
    lift_node (q := 8) (by decide) (by decide) C3_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C5_16 : (1.11114014:ℝ) ≤ C 5 16 ∧ C 5 16 ≤ 1.11114079 :=
    lift_node (q := 8) (by decide) (by decide) C5_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C7_16 : (0.39018032:ℝ) ≤ C 7 16 ∧ C 7 16 ≤ 0.39018097 :=
    lift_node (q := 8) (by decide) (by decide) C7_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C9_16 : (-0.39018097:ℝ) ≤ C 9 16 ∧ C 9 16 ≤ -0.39018032 := by
    rw [show C 9 16= -C 7 16 from mirror_node 7 16 (by decide) (by decide)]; exact ⟨neg_le_neg C7_16.2,neg_le_neg C7_16.1⟩
  have C11_16 : (-1.11114079:ℝ) ≤ C 11 16 ∧ C 11 16 ≤ -1.11114014 := by
    rw [show C 11 16= -C 5 16 from mirror_node 5 16 (by decide) (by decide)]; exact ⟨neg_le_neg C5_16.2,neg_le_neg C5_16.1⟩
  have C13_16 : (-1.66293955:ℝ) ≤ C 13 16 ∧ C 13 16 ≤ -1.6629389 := by
    rw [show C 13 16= -C 3 16 from mirror_node 3 16 (by decide) (by decide)]; exact ⟨neg_le_neg C3_16.2,neg_le_neg C3_16.1⟩
  have C15_16 : (-1.96157089:ℝ) ≤ C 15 16 ∧ C 15 16 ≤ -1.96157024 := by
    rw [show C 15 16= -C 1 16 from mirror_node 1 16 (by decide) (by decide)]; exact ⟨neg_le_neg C1_16.2,neg_le_neg C1_16.1⟩
  fin_cases j
  · change 0.038428 ≤ chordNodeSq 0 ∧ chordNodeSq 0 ≤ 0.038431
    rw [squared_node]; change _ ≤ 2-C 1 16 ∧ 2-C 1 16 ≤ _; constructor <;> linarith only [C1_16.1,C1_16.2]
  · change 0.337059 ≤ chordNodeSq 1 ∧ chordNodeSq 1 ≤ 0.337062
    rw [squared_node]; change _ ≤ 2-C 3 16 ∧ 2-C 3 16 ≤ _; constructor <;> linarith only [C3_16.1,C3_16.2]
  · change 0.888858 ≤ chordNodeSq 2 ∧ chordNodeSq 2 ≤ 0.888861
    rw [squared_node]; change _ ≤ 2-C 5 16 ∧ 2-C 5 16 ≤ _; constructor <;> linarith only [C5_16.1,C5_16.2]
  · change 1.609818 ≤ chordNodeSq 3 ∧ chordNodeSq 3 ≤ 1.609821
    rw [squared_node]; change _ ≤ 2-C 7 16 ∧ 2-C 7 16 ≤ _; constructor <;> linarith only [C7_16.1,C7_16.2]
  · change 2.390179 ≤ chordNodeSq 4 ∧ chordNodeSq 4 ≤ 2.390182
    rw [squared_node]; change _ ≤ 2-C 9 16 ∧ 2-C 9 16 ≤ _; constructor <;> linarith only [C9_16.1,C9_16.2]
  · change 3.111139 ≤ chordNodeSq 5 ∧ chordNodeSq 5 ≤ 3.111142
    rw [squared_node]; change _ ≤ 2-C 11 16 ∧ 2-C 11 16 ≤ _; constructor <;> linarith only [C11_16.1,C11_16.2]
  · change 3.662938 ≤ chordNodeSq 6 ∧ chordNodeSq 6 ≤ 3.662941
    rw [squared_node]; change _ ≤ 2-C 13 16 ∧ 2-C 13 16 ≤ _; constructor <;> linarith only [C13_16.1,C13_16.2]
  · change 3.961569 ≤ chordNodeSq 7 ∧ chordNodeSq 7 ≤ 3.961572
    rw [squared_node]; change _ ≤ 2-C 15 16 ∧ 2-C 15 16 ≤ _; constructor <;> linarith only [C15_16.1,C15_16.2]

end Littlewood.Diagrams
