module

public import Littlewood.BoundaryRoot

@[expose] public section

/-! Jensen's formula for complex polynomials, including roots on the
unit circle. Both extreme coefficients bound the Mahler measure below. -/
noncomputable section
open Real MeasureTheory Polynomial
namespace Littlewood

theorem circle_root (a : ℂ) :
    (∀ᵐ x : Torus ∂torusHaar,fourier 1 x-a ≠ 0) ∧
    Integrable (fun x : Torus => log ‖fourier 1 x-a‖) torusHaar ∧
    (∫ x : Torus,log ‖fourier 1 x-a‖ ∂torusHaar)=log (max 1 ‖a‖) := by
  by_cases ha : ‖a‖=1
  · let t : Torus := ((a.arg/(2*π):ℝ):Torus)
    have phase : fourier 1 t=a := by
      have eq : fourier 1 t=Complex.exp ((a.arg:ℂ)*Complex.I) := by
        dsimp only [t]; rw [fourier_coe_apply]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]; ring
      have h := Complex.norm_mul_exp_arg_mul_I a
      simpa only [eq,ha,Complex.ofReal_one,one_mul] using h
    have add (x y : Torus) : fourier 1 (x+y)=fourier 1 x*fourier 1 y := by
      simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
    have scale (x : Torus) : fourier 1 x-a=(fourier 1 (x+(-t))-1)*a := by
      rw [sub_mul,one_mul,← phase,← add]; simp
    have shift (x : Torus) : ‖fourier 1 x-a‖=‖1-fourier 1 (x+(-t))‖ := by
      rw [scale,norm_mul,ha,mul_one,norm_sub_rev]
    have mp := measurePreserving_add_right torusHaar (-t)
    refine ⟨?_,?_,?_⟩
    · filter_upwards [mp.quasiMeasurePreserving.ae nonzero_character_ae] with x hx
      apply norm_pos_iff.mp; rw [shift]; exact norm_pos_iff.mpr hx
    · simp_rw [shift]; exact (mp.integrable_comp log_chord_integrable_mean.1.aestronglyMeasurable).mpr log_chord_integrable_mean.1
    · simp_rw [shift]; rw [integral_add_right_eq_self (fun x : Torus => log ‖1-fourier 1 x‖) (-t),log_chord_integrable_mean.2,ha,max_self,log_one]
  · have nz (x : Torus) : fourier 1 x-a ≠ 0 := by
      intro h; exact ha ((congrArg norm (sub_eq_zero.mp h)).symm.trans (norm_character ..))
    exact ⟨Filter.Eventually.of_forall nz,(((fourier 1).continuous.sub continuous_const).norm.log
      (fun x => norm_ne_zero_iff.mpr (nz x))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),jensen_single_root ha⟩

private theorem factors_mean (l : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) :
    let f (x : Torus) := c*(l.map fun a => fourier 1 x-a).prod
    (∀ᵐ x ∂torusHaar,f x ≠ 0) ∧ Integrable (fun x => log ‖f x‖) torusHaar ∧
    (∫ x,log ‖f x‖ ∂torusHaar)=log ‖c‖+(l.map fun a => log (max 1 ‖a‖)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [hc]
  | cons a l ih =>
    let g (x : Torus) := c*(l.map fun b => fourier 1 x-b).prod
    intro f
    have id (x) : f x=(fourier 1 x-a)*g x := by dsimp only [f,g]; rw [Multiset.map_cons,Multiset.prod_cons]; ring
    obtain ⟨az,ai,am⟩ := circle_root a
    obtain ⟨gz,gi,gm⟩ := ih
    change Integrable (fun x => log ‖g x‖) torusHaar at gi
    have eq : (fun x => log ‖f x‖) =ᵐ[torusHaar] fun x => log ‖fourier 1 x-a‖ + log ‖g x‖ := by
      filter_upwards [az,gz] with x h k; rw [id,norm_mul,log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr k)]
    refine ⟨?_,(ai.add gi).congr eq.symm,?_⟩
    · filter_upwards [az,gz] with x h k; rw [id]; exact mul_ne_zero h k
    · rw [integral_congr_ae eq,integral_add ai gi,am,Multiset.map_cons,Multiset.sum_cons]
      change (∫ x,log ‖g x‖ ∂torusHaar)=_ at gm; rw [gm]; ring

theorem polynomial_log_mean (p : ℂ[X]) (hp : p ≠ 0) :
    (∀ᵐ x : Torus ∂torusHaar,p.eval (fourier 1 x) ≠ 0) ∧
    Integrable (fun x : Torus => log ‖p.eval (fourier 1 x)‖) torusHaar ∧
    (∫ x : Torus,log ‖p.eval (fourier 1 x)‖ ∂torusHaar)=
      log ‖p.leadingCoeff‖+(p.roots.map fun a => log (max 1 ‖a‖)).sum := by
  have h := factors_mean p.roots p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)
  dsimp only at h
  simpa only [← fun x : Torus => eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p) (fourier 1 x)] using h

theorem extreme_coefficients_le_mahler (p : ℂ[X]) (hp : p ≠ 0) :
    max ‖p.leadingCoeff‖ ‖p.coeff 0‖ ≤ exp (∫ x : Torus,log ‖p.eval (fourier 1 x)‖ ∂torusHaar) := by
  rw [(polynomial_log_mean p hp).2.2,exp_add,exp_log (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp))]
  have cap (l : Multiset ℂ) : 1 ≤ exp ((l.map fun a => log (max 1 ‖a‖)).sum) ∧
      ‖(l.map fun a => (0:ℂ)-a).prod‖ ≤ exp ((l.map fun a => log (max 1 ‖a‖)).sum) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,norm_mul,zero_sub,norm_neg,exp_add,
        exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖a‖))]
      exact ⟨one_le_mul_of_one_le_of_one_le (le_max_left ..) ih.1,mul_le_mul (le_max_right ..) (by simpa only [zero_sub] using ih.2) (norm_nonneg _) (zero_le_one.trans (le_max_left ..))⟩
  apply max_le
  · exact le_mul_of_one_le_right (norm_nonneg _) (cap p.roots).1
  · rw [coeff_zero_eq_eval_zero,eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p),norm_mul]
    exact mul_le_mul_of_nonneg_left (cap p.roots).2 (norm_nonneg _)

theorem laurent_extreme_coefficients (k : ℤ) (p : ℂ[X]) (hp : p ≠ 0) :
    let f (x : Torus) := fourier k x*p.eval (fourier 1 x)
    Integrable (fun x => log ‖f x‖) torusHaar ∧
    max ‖p.coeff 0‖ ‖p.leadingCoeff‖ ≤ exp (∫ x,log ‖f x‖ ∂torusHaar) := by
  intro f
  have id (x) : ‖f x‖=‖p.eval (fourier 1 x)‖ := by dsimp only [f]; rw [norm_mul,norm_character,one_mul]
  simp_rw [id]
  exact ⟨(polynomial_log_mean p hp).2.1,by rw [max_comm]; exact extreme_coefficients_le_mahler p hp⟩

end Littlewood
