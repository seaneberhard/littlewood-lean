module

public import Littlewood.DiagramPhase
public import Littlewood.SimpleRayException

@[expose] public section

/-! The test weight used in the simple-ray case. Testing a coefficient
against a single character controls all positive row polynomials. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace Littlewood.Diagrams

def chord (x : Torus) : ℝ := ‖1-fourier 1 x‖
def rowWeight (x : Torus) : ℝ := 1-chord x/2
def weightCoeff (k : ℤ) : ℝ := if k=0 then 1-2/π else 2/(π*(4*(k:ℝ)^2-1))
def rowSum (S : Finset ℤ) (x : Torus) : ℂ := ∑ m ∈ S,fourier m x

private theorem chord_c : Continuous chord := (continuous_const.sub (fourier 1).continuous).norm
private theorem weight_c : Continuous rowWeight := continuous_const.sub (chord_c.div_const 2)
private theorem weight_nn (x : Torus) : 0 ≤ rowWeight x := by
  have b := norm_sub_le (1:ℂ) (fourier 1 x)
  simp only [norm_one,norm_character] at b; unfold rowWeight chord; linarith only [b]

theorem rowWeight_moment (k : ℤ) :
    (∫ x : Torus,(rowWeight x:ℂ)*fourier k x ∂torusHaar)=(weightCoeff k:ℂ) := by
  have char := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ))) 0 k
  have mean : (∫ x : Torus,fourier k x ∂torusHaar)=if k=0 then 1 else 0 := by
    simpa only [fourierLp,ContinuousMap.inner_toLp,fourier_zero,ContinuousMap.one_apply,map_one,one_mul,mul_one,eq_comm (a := (0:ℤ))] using char
  have eq (x : Torus) : (rowWeight x:ℂ)*fourier k x=fourier k x-(2:ℂ)⁻¹*((chord x:ℂ)*fourier k x) := by
    unfold rowWeight; push_cast; ring
  have cont : Continuous (fun x : Torus => (2:ℂ)⁻¹*((chord x:ℂ)*fourier k x)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp chord_c).mul (fourier k).continuous)
  rw [integral_congr_ae (.of_forall eq),integral_sub ((fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_const_mul,mean]
  unfold chord; rw [chord_moment]; unfold weightCoeff
  split_ifs with hk
  · subst k; push_cast; ring
  · rw [show 1-4*(k:ℝ)^2 = -(4*(k:ℝ)^2-1) by ring,mul_neg,div_neg]; push_cast; ring

theorem weightCoeff_nonneg (k : ℤ) : 0 ≤ weightCoeff k := by
  unfold weightCoeff; split_ifs with h
  · have := (div_le_one (by exact pi_pos)).mpr (by linarith only [pi_gt_three] : 2 ≤ π); linarith
  · have sq : 1 ≤ k^2 := by have pos := mul_self_pos.mpr h; rw [sq]; omega
    have sr : (1:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast sq
    apply div_nonneg (by norm_num); exact mul_nonneg pi_pos.le (by linarith)

private theorem weight_shift (k m : ℤ) :
    (∫ x : Torus,(rowWeight x:ℂ)*fourier (-k) x*fourier m x ∂torusHaar)=(weightCoeff (m-k):ℂ) := by
  simpa only [sub_eq_add_neg,fourier_add,mul_comm (fourier m _),mul_assoc] using rowWeight_moment (m-k)

private theorem compact_int {f : Torus → ℂ} (hf : Continuous f) : Integrable f torusHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem weighted_test (F : Torus → ℂ) (hf : Continuous F) (k : ℤ) :
    (∫ x : Torus,(rowWeight x:ℂ)*fourier (-k) x*F x ∂torusHaar).re ≤ ∫ x : Torus,rowWeight x*‖F x‖ ∂torusHaar := by
  have i : Integrable (fun x : Torus => (rowWeight x:ℂ)*fourier (-k) x*F x) torusHaar := compact_int (((Complex.continuous_ofReal.comp weight_c).mul (fourier (-k)).continuous).mul hf)
  have c := weight_c.mul hf.norm
  have r : (∫ x : Torus,((rowWeight x:ℂ)*fourier (-k) x*F x).re ∂torusHaar) = (∫ x : Torus,(rowWeight x:ℂ)*fourier (-k) x*F x ∂torusHaar).re := integral_re i
  rw [← r]
  apply integral_mono i.re (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x; change ((rowWeight x:ℂ)*fourier (-k) x*F x).re ≤ _; apply (Complex.re_le_norm _).trans; simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn x),norm_character,mul_one,Pi.mul_apply,le_refl]

private theorem rowSum_c (S : Finset ℤ) : Continuous (rowSum S) := continuous_finsetSum _ fun m _ => (fourier m).continuous

private theorem row_sum_moment (S : Finset ℤ) (k : ℤ) :
    (∫ x : Torus,(rowWeight x:ℂ)*fourier (-k) x*rowSum S x ∂torusHaar)=↑(∑ m ∈ S,weightCoeff (m-k)) := by
  simp only [rowSum,mul_sum]
  have i (m : ℤ) : Integrable (fun x : Torus => (rowWeight x:ℂ)*fourier (-k) x*fourier m x) torusHaar := compact_int (((Complex.continuous_ofReal.comp weight_c).mul (fourier (-k)).continuous).mul (fourier m).continuous)
  rw [integral_finsetSum S (fun m _ => i m)]
  simp only [weight_shift,Complex.ofReal_sum]

theorem pure_row_bound (S : Finset ℤ) (k : ℤ) (hk : k∈S) :
    1-2/π ≤ ∫ x : Torus,rowWeight x*‖rowSum S x‖ ∂torusHaar := by
  have b := weighted_test _ (rowSum_c S) k
  rw [row_sum_moment,Complex.ofReal_re] at b
  have v := single_le_sum (f := fun m => weightCoeff (m-k)) (fun i _ => weightCoeff_nonneg (i-k)) hk
  simpa [weightCoeff] using v.trans b

theorem chord_mean : (∫ x : Torus,chord x ∂torusHaar)=4/π := by
  have h := chord_distribution (fun u => u); rw [intervalIntegral.integral_const_mul,integral_sin] at h
  change (∫ x : Torus,chord x ∂torusHaar) = _ at h
  rw [h,Real.cos_zero,Real.cos_pi]; ring

theorem chord_square_mean : (∫ x : Torus,chord x^2 ∂torusHaar)=2 := by
  have h := chord_distribution (fun u => u^2)
  simp only [mul_pow] at h
  rw [intervalIntegral.integral_const_mul,integral_sin_sq] at h
  change (∫ x : Torus,chord x^2 ∂torusHaar)=_ at h
  rw [h]; simp only [Real.sin_zero,Real.sin_pi,zero_mul]; field_simp; ring

theorem weight_chord_mean :
    (∫ x : Torus,rowWeight x*chord x ∂torusHaar)=4/π-1 := by
  have eq (x) : rowWeight x*chord x=chord x-(1/2)*chord x^2 := by unfold rowWeight; ring
  have cI : Integrable chord torusHaar :=
    chord_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c2I : Integrable (fun x => chord x^2) torusHaar :=
    ((continuous_pow 2).comp chord_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x : Torus,chord x-(1/2)*chord x^2 ∂torusHaar := integral_congr_ae (.of_forall eq)
    _ = (∫ x : Torus,chord x ∂torusHaar)-(∫ x : Torus,(1/2)*chord x^2 ∂torusHaar) :=
      integral_sub (f := chord) (g := fun x => (1/2)*chord x^2) cI (c2I.const_mul _)
    _ = _ := by rw [chord_mean,integral_const_mul,chord_square_mean]; ring

private theorem weighted_gain (F : Torus → ℂ) (hf : Continuous F) :
    (∫ x : Torus,rowWeight x*(‖F x‖-chord x) ∂torusHaar)=(∫ x : Torus,rowWeight x*‖F x‖ ∂torusHaar)-(4/π-1) := by
  have ci (f : Torus → ℝ) (h : Continuous f) := h.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  simp_rw [mul_sub]; rw [integral_sub (f := fun x => rowWeight x * ‖F x‖) (g := fun x => rowWeight x * chord x) (ci _ (weight_c.mul hf.norm)) (ci _ (weight_c.mul chord_c)),weight_chord_mean]

theorem pure_row_gain (S : Finset ℤ) (hn : S.Nonempty) :
    2-6/π ≤ ∫ x : Torus,rowWeight x*(‖rowSum S x‖-chord x) ∂torusHaar := by
  obtain ⟨k,hk⟩ := hn; rw [weighted_gain _ (rowSum_c S)]
  rw [show 2-6/π = (1-2/π)-(4/π-1) by ring]; exact sub_le_sub_right (pure_row_bound S k hk) _

def mixedRow (S : Finset ℤ) (x : Torus) : ℂ := 1-fourier 1 x+rowSum S x

private theorem mixed_c (S : Finset ℤ) : Continuous (mixedRow S) :=
  (continuous_const.sub (fourier 1).continuous).add (rowSum_c S)

private theorem distant_mixed_bound (S : Finset ℤ) (k : ℤ) (hk : k∈S) (far : 2 ≤ |1-k|) :
    0 ≤ ∫ x : Torus,rowWeight x*(‖mixedRow S x‖-chord x) ∂torusHaar := by
  let W (x : Torus) := (rowWeight x:ℂ)*fourier (-k) x
  have wc : Continuous W := (Complex.continuous_ofReal.comp weight_c).mul (fourier (-k)).continuous
  have e (x : Torus) : W x*mixedRow S x=(W x*fourier 0 x-W x*fourier 1 x)+W x*rowSum S x := by
    simp [mixedRow,mul_add,mul_sub]
  have b := weighted_test _ (mixed_c S) k
  change (∫ x : Torus,W x*mixedRow S x ∂torusHaar).re ≤ _ at b
  simp_rw [e] at b
  have ci (j : ℤ) : Integrable (fun x => W x*fourier j x) torusHaar := compact_int (wc.mul (fourier j).continuous)
  have si : Integrable (fun x => W x*rowSum S x) torusHaar := compact_int (wc.mul (rowSum_c S))
  rw [integral_add (f := fun x => W x*fourier 0 x-W x*fourier 1 x) ((ci 0).sub (ci 1)) si,integral_sub (ci 0) (ci 1)] at b
  dsimp only [W] at b
  rw [weight_shift,weight_shift,row_sum_moment,← Complex.ofReal_sub,← Complex.ofReal_add,Complex.ofReal_re] at b
  have v := single_le_sum (f := fun m => weightCoeff (m-k)) (fun i _ => weightCoeff_nonneg (i-k)) hk
  change weightCoeff (k-k) ≤ ∑ m ∈ S,weightCoeff (m-k) at v
  rw [sub_self,show weightCoeff 0=1-2/π by simp [weightCoeff]] at v
  have hz : 1-k ≠ 0 := by intro eq; rw [eq,abs_zero] at far; omega
  have sq : (4:ℝ) ≤ ((1-k:ℤ):ℝ)^2 := by
    have aux := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) far 2
    rw [sq_abs] at aux; exact_mod_cast aux
  have ub : weightCoeff (1-k) ≤ 2/(15*π) := by
    rw [weightCoeff,if_neg hz]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by have := mul_le_mul_of_nonneg_left (show 15 ≤ 4*((1-k:ℤ):ℝ)^2-1 by linarith) pi_pos.le; linarith only [this])
  have margin : 4/π-1 ≤ 1-2/π-2/(15*π) := by
    have v : (4+2+2/15:ℝ)/π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d6])
    rw [add_div,add_div] at v; rw [show 2/(15*π)=(2/15)/π by ring]; linarith only [v]
  rw [weighted_gain _ (mixed_c S)]
  linarith only [b,weightCoeff_nonneg (0-k),v,ub,margin]

private theorem exceptional_norm (x : Torus) : ‖mixedRow {2} x‖=|1-chord x^2| := by
  let w := fourier 1 x
  have unit : ‖w‖=1 := norm_character _ _
  have prod : w*(starRingEnd ℂ) w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]; norm_num
  have t := Complex.mul_conj (1-w)
  rw [Complex.normSq_eq_norm_sq,map_sub,map_one] at t
  have two : fourier 2 x=w*w := fourier_add (m := 1) (n := 1)
  have eq : mixedRow {2} x=w*((1-chord x^2:ℝ):ℂ) := by
    simp only [mixedRow,rowSum,sum_singleton,two,chord,Complex.ofReal_sub,Complex.ofReal_one]
    change 1-w+w*w=w*(1-↑(‖1-w‖^2)); rw [← t]; linear_combination (w-1)*prod
  rw [eq,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- The first bound in (4.4) for every mixed row. Together with
`pure_row_gain` this includes the quantitative gain on the leading row. -/
theorem mixed_row_gain (S : Finset ℤ) (off : ∀ m ∈ S,m≠0 ∧ m≠1) :
    0 ≤ ∫ x : Torus,rowWeight x*(‖mixedRow S x‖-chord x) ∂torusHaar := by
  by_cases far : ∃ k ∈ S,2 ≤ |1-k|
  · obtain ⟨k,hk,d⟩ := far; exact distant_mixed_bound S k hk d
  by_cases empty : S=∅
  · subst S; simp [mixedRow,rowSum,chord]
  have eq : S={2} := by
    have all2 (k : ℤ) (hk : k∈S) : k=2 := by
      have d := not_le.mp (fun h => far ⟨k,hk,h⟩); have o := off k hk; rw [abs_lt] at d; omega
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
    ext m; simp only [mem_singleton]; exact ⟨all2 m,fun hm => (hm.trans (all2 k hk).symm) ▸ hk⟩
  subst S; simp_rw [exceptional_norm]; exact exceptional_chord_gain.le

end Littlewood.Diagrams
