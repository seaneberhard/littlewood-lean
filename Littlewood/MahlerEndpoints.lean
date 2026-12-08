module

public import Littlewood.PolynomialCompletion

@[expose] public section

/-! Both inequalities of Proposition 2.32 for the two admissible
denominators. Values at finitely many poles do not affect the means. -/
noncomputable section
open Real Polynomial MeasureTheory Filter
namespace Littlewood

inductive EndpointDenominator (n : ℕ) : ℂ[X] → Prop
  | one (hn : 0 < n) : EndpointDenominator n 1
  | binomial (phase : ℂ) (unit : ‖phase‖=1) (m : ℕ) (hm : 0 < m) (hmn : m < n) :
      EndpointDenominator n (1-C phase*X^m)

private theorem EndpointDenominator.properties {n : ℕ} {W : ℂ[X]} (w : EndpointDenominator n W) :
    W.natDegree < n ∧ W.eval 0=1 ∧ finiteLog torusHaar (polynomialSquare W) ∧ geometricMean torusHaar (polynomialSquare W)=1 := by
  classical
  cases w with
  | one hn =>
    have eq : polynomialSquare (1:ℂ[X])=fun _ => 1 := by funext; simp [polynomialSquare]
    rw [eq]; simp [hn,finiteLog,geometricMean_const]
  | binomial a ha m hm mn =>
    let W : ℂ[X] := 1-C a*X^m
    have an : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    have degree : (1:ℂ[X]).degree<(C a*X^m).degree := by rw [degree_one,degree_C_mul_X_pow _ an]; exact_mod_cast hm
    have lead : W.leadingCoeff= -a := by dsimp only [W]; rw [leadingCoeff_sub_of_degree_lt' degree,leadingCoeff_C_mul_X_pow]
    have nz : W ≠ 0 := leadingCoeff_ne_zero.mp (lead.trans_ne (neg_ne_zero.mpr an))
    have deg : W.natDegree < n := (natDegree_sub_le ..).trans_lt (max_lt (by simpa using lt_trans hm mn) ((natDegree_C_mul_X_pow_le a m).trans_lt mn))
    have at0 : W.eval 0=1 := by simp [W,zero_pow hm.ne']
    have root (z : ℂ) (hz : z ∈ W.roots) : ‖z‖=1 := by
      have e := (mem_roots'.mp hz).2
      change (1-C a*X^m).eval z=0 at e
      rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,sub_eq_zero] at e
      have ne := congrArg norm e
      rw [norm_one,norm_mul,ha,norm_pow,one_mul] at ne
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (ne.symm.trans (one_pow _).symm)
    have sum : (W.roots.map fun z => log (max 1 ‖z‖)).sum=0 := by
      have e := Multiset.map_congr (s := W.roots) rfl (fun z hz => show log (max 1 ‖z‖)=0 by rw [root z hz,max_self,log_one])
      rw [e]; simp
    obtain ⟨pole,integ,avg⟩ := polynomial_log_mean W nz
    have logs (x) : log (polynomialSquare W x)=2*log ‖W.eval (fourier 1 x)‖ := by simp [polynomialSquare,log_pow]
    have good : finiteLog torusHaar (polynomialSquare W) := ⟨pole.mono fun x hx => pow_pos (norm_pos_iff.mpr hx) 2,
      by simp_rw [logs]; exact integ.const_mul 2⟩
    refine ⟨deg,at0,good,?_⟩
    change geometricMean torusHaar (polynomialSquare W)=1
    rw [geometricMean,if_pos good]; simp_rw [logs]; rw [integral_const_mul,avg,sum,lead,norm_neg,ha,log_one]; norm_num

def quotientValue (V W : ℂ[X]) (x : Torus) := V.eval (fourier 1 x)/W.eval (fourier 1 x)

private theorem clear_denominator {n : ℕ} {W : ℂ[X]} (w : EndpointDenominator n W) (p : ℂ[X]) (T : ℝ) :
    geometricMean torusHaar (fun x => T+‖quotientValue p W x‖^2)=
      geometricMean torusHaar (fun x => T*polynomialSquare W x+polynomialSquare p x) := by
  obtain ⟨_,_,good,one⟩ := w.properties
  have eq : ((fun x => T+‖quotientValue p W x‖^2)*polynomialSquare W) =ᵐ[torusHaar]
      fun x => T*polynomialSquare W x+polynomialSquare p x := by
    filter_upwards [good.1] with x hx
    have nz : ‖W.eval (fourier 1 x)‖ ≠ 0 := fun h => (by simpa only [polynomialSquare,h,zero_pow (by decide : 2 ≠ 0),lt_self_iff_false] using hx)
    change (T+‖p.eval (fourier 1 x)/W.eval (fourier 1 x)‖^2)*‖W.eval (fourier 1 x)‖^2=_
    rw [norm_div,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 nz)]; rfl
  rw [← geometricMean_congr eq,geometricMean_product good,one,mul_one]

/-- T=t², S=s². The argument of twoTerm is r²=T−uS. -/
theorem mahler_endpoint_estimate {n : ℕ} (V W : ℂ[X]) (hv : V.natDegree ≤ n) (w : EndpointDenominator n W)
    {T S u : ℝ} (hs : 0 ≤ S) (hu : 0 ≤ u) (ul : u<1) (_hr : 0<T-u*S)
    (budget : u*(T-u*S+(‖V.eval 0‖+‖V.coeff n‖)^2) ≤ T-u*S) :
    twoTerm (T-u*S) ‖V.eval 0‖ ‖V.coeff n‖+
      u*geometricMean torusHaar (fun x => S+‖quotientValue (V-endpointPart n V W) W x‖^2) ≤
      geometricMean torusHaar (fun x => T+‖quotientValue V W x‖^2) := by
  rw [clear_denominator w,clear_denominator w]
  exact cleared_endpoint_estimate V W hv w.properties.1 w.properties.2.1 hs hu ul budget

theorem mahler_endpoint_remainder {n : ℕ} (V W : ℂ[X]) (hv : V.natDegree ≤ n) (w : EndpointDenominator n W)
    {T : ℝ} (ht : 0<T) (endpoints : V.eval 0 ≠ 0 ∨ V.coeff n ≠ 0) :
    twoTerm T ‖V.eval 0‖ ‖V.coeff n‖+
      T/(T+(‖V.eval 0‖+‖V.coeff n‖)^2)*(geometricMean torusHaar (fun x => ‖quotientValue (V-endpointPart n V W) W x‖))^2 ≤
      geometricMean torusHaar (fun x => T+‖quotientValue V W x‖^2) := by
  let k := (‖V.eval 0‖+‖V.coeff n‖)^2
  have kp : 0<k := by
    apply pow_pos; rcases endpoints with h|h
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr h)
  have den := add_pos ht kp
  have bound := mahler_endpoint_estimate V W hv w (T := T) (S := 0) (u := T/(T+k)) le_rfl (div_nonneg ht.le den.le)
    ((div_lt_one den).mpr (lt_add_of_pos_right T kp)) (by simpa using ht)
    (by simp only [mul_zero,sub_zero]; exact (div_mul_cancel₀ _ den.ne').le)
  simp only [mul_zero,sub_zero,zero_add] at bound
  rw [geometricMean_square (Eventually.of_forall (fun x => norm_nonneg (quotientValue (V-endpointPart n V W) W x)))] at bound
  exact bound

end Littlewood
