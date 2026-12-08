module

public import Littlewood.Differences
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The coefficient inequality in Lemma 2.34(ii) for finite prefixes of an
arbitrary increasing frequency sequence. The two estimates for the off-diagonal
and output coefficients use Bessel's inequality on different sets of indices. -/
noncomputable section
open Finset Real
namespace Littlewood.InverseLayer

def prefixMass (a : ℕ → ℂ) (p : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range N,‖a j‖*p^j

private theorem weighted_bessel {p E : ℝ} (hp : 0<p) (pl : p<1) (S : Finset ℕ)
    (r : ℕ → ℕ) (inj : Set.InjOn r S) (f : ℕ → ℂ) (energy : ∑ i ∈ S,‖f i‖^2 ≤ E) :
    (∑ i ∈ S,(√(1-p^2)*p^(r i))*‖f i‖) ≤ √E := by
  have d : 0<1-p^2 := by nlinarith only [mul_pos hp (sub_pos.mpr pl),pl]
  have total := (hasSum_geometric_of_lt_one (sq_nonneg p) (by linarith only [d])).summable
  have small := total.sum_le_tsum (S.image r) (fun i _ => pow_nonneg (sq_nonneg p) i)
  rw [tsum_geometric_of_lt_one (sq_nonneg p) (by linarith only [d]),sum_image inj] at small
  have normalize : (∑ i ∈ S,(√(1-p^2)*p^(r i))^2) ≤ 1 := by
    have form (i) : (√(1-p^2)*p^(r i))^2=(1-p^2)*(p^2)^(r i) := by
      rw [mul_pow,sq_sqrt d.le,← pow_mul,← pow_mul,mul_comm (r i)]
    simp_rw [form]; rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left small d.le).trans_eq (mul_inv_cancel₀ d.ne')
  apply le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq (R := ℝ) S (fun i => √(1-p^2)*p^(r i)) (fun i => ‖f i‖)).trans
  exact (mul_le_mul_of_nonneg_right normalize (sum_nonneg fun _ _ => sq_nonneg _)).trans (by simpa using energy)

private theorem triangle_prefix (N : ℕ) (a q v : ℕ → ℂ) (n : ℕ → ℕ) {p Q V : ℝ}
    (hp : 0<p) (pl : p<1) (inc : StrictMono n)
    (coeff : ∀ i<N,v (n i)=∑ j ∈ range (i+1),a j*q (n i-n j))
    (input : ∀ S : Finset ℕ,0 ∉ S → ∑ k ∈ S,‖q k‖^2 ≤ Q)
    (output : ∀ S : Finset ℕ,∑ k ∈ S,‖v k‖^2 ≤ V) :
    (√(1-p^2)*‖q 0‖)*prefixMass a p N ≤ √V+(p*prefixMass a p N)*√Q := by
  let w (i : ℕ) := √(1-p^2)*p^i
  let err (i j : ℕ) := if j < i then w i*(‖a j‖*‖q (n i-n j)‖) else 0
  have row (i : ℕ) (hi : i ∈ range N) :
      (√(1-p^2)*‖q 0‖)*(‖a i‖*p^i) ≤ w i*‖v (n i)‖+∑ j ∈ range N,err i j := by
    have e := coeff i (mem_range.mp hi)
    rw [sum_range_succ,Nat.sub_self] at e
    have eq : a i*q 0=v (n i)-∑ j ∈ range i,a j*q (n i-n j) := by rw [e]; ring
    have h := (norm_sub_le (v (n i)) (∑ j ∈ range i,a j*q (n i-n j))).trans
      (add_le_add le_rfl (norm_sum_le (range i) (fun j => a j*q (n i-n j))))
    rw [← eq,norm_mul] at h
    simp only [norm_mul] at h
    have ex : ∑ j ∈ range N,err i j=∑ j ∈ range i,w i*(‖a j‖*‖q (n i-n j)‖) := by
      dsimp only [err]; rw [← sum_filter]; congr 1
      have iN := mem_range.mp hi
      ext j; simp only [mem_filter,mem_range]; omega
    rw [ex,← mul_sum,← mul_add]
    exact (by dsimp only [w]; ring : (√(1-p^2)*‖q 0‖)*(‖a i‖*p^i)=w i*(‖a i‖*‖q 0‖)).le.trans
      (mul_le_mul_of_nonneg_left h (by dsimp [w]; positivity))
  have column (j : ℕ) : (∑ i ∈ range N,err i j) ≤ (p*(‖a j‖*p^j))*√Q := by
    let S := (range N).filter (fun i => j < i)
    let r (i : ℕ) := i-(j+1)
    let k (i : ℕ) := n i-n j
    have gt {i} (hi : i ∈ S) := (mem_filter.mp hi).2
    have ri : Set.InjOn r S := fun i hi t ht e => by have := gt hi; have := gt ht; dsimp [r] at e; omega
    have ki : Set.InjOn k S := fun i hi t ht e => inc.injective (by
      have := inc (gt hi); have := inc (gt ht); dsimp [k] at e; omega)
    have no : 0 ∉ S.image k := by
      intro h; obtain ⟨i,hi,e⟩ := mem_image.mp h; have := inc (gt hi); dsimp [k] at e; omega
    have budget := input (S.image k) no; rw [sum_image ki] at budget
    have l := weighted_bessel hp pl S r ri (fun i => q (k i)) budget
    have form (i : ℕ) (hi : i ∈ S) :
        w i*(‖a j‖*‖q (n i-n j)‖)=(p*(‖a j‖*p^j))*((√(1-p^2)*p^(r i))*‖q (k i)‖) := by
      have eq : i=j+1+r i := by have := gt hi; dsimp [r]; omega
      dsimp only [w,k]; rw [show p^i=p^j*p*p^(r i) by rw [← pow_succ,← pow_add,← eq]]; ring
    dsimp only [err]; rw [← sum_filter]; change (∑ i ∈ S,_) ≤ _
    rw [sum_congr rfl form,← mul_sum]; exact mul_le_mul_of_nonneg_left l (by positivity)
  have budget := output ((range N).image n); rw [sum_image inc.injective.injOn] at budget
  have main := weighted_bessel hp pl (range N) id (Function.injective_id.injOn) (fun i => v (n i)) budget
  have rows := sum_le_sum row
  rw [sum_add_distrib,← mul_sum,sum_comm (s := range N) (t := range N) (f := err)] at rows
  apply rows.trans
  apply add_le_add main
  apply (sum_le_sum fun j _ => column j).trans_eq
  rw [← sum_mul,← mul_sum]; rfl

/-- Squaring after a two-dimensional Cauchy inequality gives the sharp
coefficient budget at the origin of the analytic multiplier. -/
theorem prefix_bound (N : ℕ) (a q v : ℕ → ℂ) (n : ℕ → ℕ) {p t Q V : ℝ}
    (hp : 0<p) (pl : p<1) (tp : 0<t) (inc : StrictMono n)
    (coeff : ∀ i<N,v (n i)=∑ j ∈ range (i+1),a j*q (n i-n j))
    (input : ∀ S : Finset ℕ,0 ∉ S → ∑ k ∈ S,‖q k‖^2 ≤ Q)
    (output : ∀ S : Finset ℕ,∑ k ∈ S,‖v k‖^2 ≤ V)
    (budget : ‖q 0‖^2+Q+V/t^2 ≤ 1) :
    (t^2+(prefixMass a p N)^2)*‖q 0‖^2 ≤ t^2+(p*prefixMass a p N)^2 := by
  let A := prefixMass a p N
  have qp : 0 ≤ Q := by simpa using input ∅ (by simp)
  have vp : 0 ≤ V := by simpa using output ∅
  have ap : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hp.le i)
  have d : 0 ≤ 1-p^2 := by nlinarith only [mul_pos hp (sub_pos.mpr pl),pl]
  have raw := triangle_prefix N a q v n hp pl inc coeff input output
  change (√(1-p^2)*‖q 0‖)*A ≤ _ at raw
  have sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) ap) raw 2
  have v2 : (√V/t)^2=V/t^2 := by rw [div_pow,sq_sqrt vp]
  have qa := sq_sqrt qp
  have cs : (√V+p*A*√Q)^2 ≤ (t^2+(p*A)^2)*(V/t^2+Q) := by
    calc
      _ = (t*(√V/t)+(p*A)*√Q)^2 := by rw [← mul_div_assoc,mul_div_cancel_left₀ _ tp.ne']
      _ ≤ (t^2+(p*A)^2)*((√V/t)^2+(√Q)^2) := by nlinarith only [sq_nonneg (t*√Q-(p*A)*(√V/t))]
      _ = _ := by rw [v2,qa]
  have b : V/t^2+Q ≤ 1-‖q 0‖^2 := by linarith only [budget]
  have endBound := cs.trans (mul_le_mul_of_nonneg_left b (by positivity))
  simp only [mul_pow,sq_sqrt d] at sq
  change (t^2+A^2)*‖q 0‖^2 ≤ t^2+(p*A)^2
  change _ ≤ (√V+p*A*√Q)^2 at sq
  linarith only [sq.trans endBound]

end Littlewood.InverseLayer
