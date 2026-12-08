module

public import Littlewood.RootMean

@[expose] public section

/-! Logarithmic quadrature over the sixteen solutions of w^16 = −1.
A quartic with no roots in the open annulus (2/3,3/2) pays at most
one quarter of log(1+(2/3)^16) in the geometric-mean estimate. -/
noncomputable section
open MeasureTheory Polynomial Real
namespace Littlewood.Diagrams

def quadraturePoints : Multiset ℂ := nthRoots 16 (-1)

theorem nodes_card : quadraturePoints.card=16 := by
  change (X^16-C (-1) : ℂ[X]).roots.card=16
  calc
    _ = (X^16-C (-1) : ℂ[X]).natDegree := by
      simpa only [map_id] using (natDegree_eq_card_roots (IsAlgClosed.splits (X^16-C (-1) : ℂ[X]))).symm
    _ = 16 := Polynomial.natDegree_X_pow_sub_C

theorem norm_at_node (x : ℂ) (hx : x ∈ quadraturePoints) : ‖x‖=1 := by
  have eq := (mem_nthRoots (by decide : 0<16)).mp hx
  have h := congrArg norm eq
  simp only [norm_pow,norm_neg,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1) (by decide : 16 ≠ 0)).mp (h.trans (one_pow 16).symm)

private theorem log_product (l : Multiset ℂ) (f : ℂ → ℂ) (nz : ∀ x ∈ l,f x ≠ 0) :
    log ‖(l.map f).prod‖=(l.map fun x => log ‖f x‖).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    have nh (x) (hx : x ∈ l) := nz x (Multiset.mem_cons_of_mem hx)
    have np : (l.map f).prod ≠ 0 := by
      rw [Ne,Multiset.prod_eq_zero_iff]; simpa using (fun x hx => nh x hx)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,norm_mul,
      log_mul (norm_ne_zero_iff.mpr (nz a (Multiset.mem_cons_self ..))) (norm_ne_zero_iff.mpr np),ih nh]

private theorem root_quadrature (a : ℂ) (ann : ‖a‖ ≤ 2/3 ∨ 3/2 ≤ ‖a‖) :
    (quadraturePoints.map fun x => log ‖x-a‖).sum ≤ 16*log (max 1 ‖a‖)+log (1+(2/3:ℝ)^16) := by
  have ne : ‖a‖ ≠ 1 := by rcases ann with h|h <;> linarith
  have nz (x) (hx : x ∈ quadraturePoints) : a-x ≠ 0 := fun e => ne ((congrArg norm (sub_eq_zero.mp e)).trans (norm_at_node _ hx))
  have rootProd : (quadraturePoints.map fun x => a-x).prod=a^16+1 := by
    let p : ℂ[X] := X^16-C (-1)
    have h := eval_eq_prod_roots_sub_of_monic_of_splits_id (monic_X_pow_sub_C (-1:ℂ) (by decide : 16≠0)) (IsAlgClosed.splits _) a
    simpa [quadraturePoints,nthRoots] using h.symm
  have sum : (quadraturePoints.map fun x => log ‖x-a‖).sum=log ‖a^16+1‖ := by
    rw [← rootProd,log_product _ _ nz]; congr 1; congr 1; funext x; rw [norm_sub_rev]
  have scaled : ‖a^16+1‖ ≤ (max 1 ‖a‖)^16*(1+(2/3:ℝ)^16) := by
    apply (norm_add_le ..).trans; rw [norm_pow,norm_one]
    rcases ann with small|large
    · rw [max_eq_left (by linarith),one_pow,one_mul,add_comm]; gcongr
    · rw [max_eq_right (by linarith),mul_add,mul_one,← mul_pow]
      apply add_le_add_right
      have h : 1 ≤ ‖a‖*(2/3) := by linarith
      simpa using pow_le_pow_left₀ zero_le_one h 16
  have pos : 0 < ‖a^16+1‖ := by rw [← rootProd]; apply norm_pos_iff.mpr; rw [Ne,Multiset.prod_eq_zero_iff]; simpa using nz
  rw [sum]; apply (Real.log_le_log pos scaled).trans_eq
  rw [Real.log_mul (pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..)))) (by positivity),Real.log_pow]; norm_num

private def quad (f : ℂ → ℂ) := (quadraturePoints.map fun x => log ‖f x‖).sum

private def circleLog (f : ℂ → ℂ) := ∫ x : Torus,log ‖f (fourier 1 x)‖ ∂torusHaar

private theorem continuous_factors (l : Multiset ℂ) : Continuous (fun z : ℂ => (l.map fun b => z-b).prod) := by
  induction l using Multiset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℂ => (1:ℂ)))
  | cons b l hh => simp only [Multiset.map_cons,Multiset.prod_cons]; exact (continuous_id.sub continuous_const).mul hh

private theorem root_list_bound (l : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) (ann : ∀ a ∈ l,‖a‖ ≤ 2/3 ∨ 3/2 ≤ ‖a‖) :
    let f (z : ℂ) := c*(l.map fun a => z-a).prod
    quad f ≤ 16*circleLog f+l.card*log (1+(2/3:ℝ)^16) := by
  induction l using Multiset.induction_on generalizing c with
  | empty => simp [quad,circleLog,nodes_card]; linarith
  | cons a l ih =>
    intro f
    let g (z : ℂ) := c*(l.map fun b => z-b).prod
    have ann' (b) (hb : b ∈ l) := ann b (Multiset.mem_cons_of_mem hb)
    have away (b) (hb : b ∈ a::ₘl) : ‖b‖ ≠ 1 := by rcases ann b hb with h|h <;> linarith
    have rootNZ (b) (hb : b ∈ a::ₘl) (z : ℂ) (hz : ‖z‖=1) : z-b ≠ 0 := fun h => away b hb ((congrArg norm (sub_eq_zero.mp h)).symm.trans hz)
    have gNZ (z : ℂ) (hz : ‖z‖=1) : g z ≠ 0 := by
      apply mul_ne_zero hc; rw [Ne,Multiset.prod_eq_zero_iff]; simpa using (fun b hb => rootNZ b (Multiset.mem_cons_of_mem hb) z hz)
    have formula (z : ℂ) (hz : ‖z‖=1) : log ‖f z‖=log ‖z-a‖+log ‖g z‖ := by
      have eq : f z=(z-a)*g z := by dsimp only [f,g]; rw [Multiset.map_cons,Multiset.prod_cons]; ring
      rw [eq,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (rootNZ a (Multiset.mem_cons_self ..) z hz)) (norm_ne_zero_iff.mpr (gNZ z hz))]
    have q : quad f=(quadraturePoints.map fun z => log ‖z-a‖).sum+quad g := by
      dsimp only [quad]; rw [← Multiset.sum_map_add]; apply congrArg Multiset.sum
      apply Multiset.map_congr rfl; exact fun z hz => formula z (norm_at_node z hz)
    have cg : Continuous g := continuous_const.mul (continuous_factors l)
    have c₁ : Continuous (fun x : Torus => log ‖fourier 1 x-a‖) := ((fourier 1).continuous.sub continuous_const).norm.log
      (fun x => norm_ne_zero_iff.mpr (rootNZ a (Multiset.mem_cons_self ..) _ (norm_character ..)))
    have c₂ : Continuous (fun x : Torus => log ‖g (fourier 1 x)‖) := (cg.comp (fourier 1).continuous).norm.log
      (fun x => norm_ne_zero_iff.mpr (gNZ _ (norm_character ..)))
    have avg : circleLog f=log (max 1 ‖a‖)+circleLog g := by
      dsimp only [circleLog]; simp_rw [fun x : Torus => formula (fourier 1 x) (norm_character ..)]
      rw [integral_add (c₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (c₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),jensen_single_root (away a (Multiset.mem_cons_self ..))]
    have one := root_quadrature a (ann a (Multiset.mem_cons_self ..))
    have rest := ih c hc ann'
    change quad g ≤ 16*circleLog g+_ at rest
    rw [q,avg,Multiset.card_cons,Nat.cast_add,Nat.cast_one]; linarith only [one,rest]

/-- The average log modulus at the sixteen nodes is within the explicit
one-sided error of the Haar log mean, for any eligible complex quartic. -/
theorem annular_quartic_bound (p : ℂ[X]) (hp : p ≠ 0) (deg : p.natDegree ≤ 4)
    (ann : ∀ a ∈ p.roots,‖a‖ ≤ 2/3 ∨ 3/2 ≤ ‖a‖) :
    (quadraturePoints.map fun x => log ‖p.eval x‖).sum/16 ≤
      (∫ x : Torus,log ‖p.eval (fourier 1 x)‖ ∂torusHaar)+log (1+(2/3:ℝ)^16)/4 := by
  have h := root_list_bound p.roots p.leadingCoeff (leadingCoeff_ne_zero.mpr hp) ann
  have eq (z : ℂ) := eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p) z
  change quad (fun z => p.leadingCoeff*_ ) ≤ 16*circleLog _+_ at h
  simp_rw [← eq] at h
  have r : (p.roots.card:ℝ) ≤ 4 := by exact_mod_cast (card_roots' p).trans deg
  have pos : 0 ≤ log (1+(2/3:ℝ)^16) := log_nonneg (by norm_num)
  dsimp only [quad,circleLog] at h
  linarith only [h,mul_le_mul_of_nonneg_right r pos]

end Littlewood.Diagrams
