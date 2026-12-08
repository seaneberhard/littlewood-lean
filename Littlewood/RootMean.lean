module

public import Littlewood.LimitTorus
public import Littlewood.Outer
public import Littlewood.ChordProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! The one-variable Jensen identity for linear factors away from
the unit circle, as needed for the annular quadrature in (4.11). -/
noncomputable section
open MeasureTheory Finset Real
namespace Littlewood

theorem mean_log_small_character {c : ℂ} (hc : ‖c‖<1) (k : ℤ) (hk : k ≠ 0) :
    (∫ x : Torus,log ‖1-c*fourier k x‖ ∂torusHaar)=0 := by
  let T (n : ℕ) (x : Torus) := (c*fourier k x)^n/(n:ℂ)
  have hn (x : Torus) : ‖c*fourier k x‖=‖c‖ := by rw [norm_mul,norm_character,mul_one]
  have hi (n : ℕ) : Integrable (T n) torusHaar :=
    (((continuous_const.mul (fourier k).continuous).pow n).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun n => ∫ x,‖T n x‖ ∂torusHaar) := by
    apply Summable.of_nonneg_of_le (f := fun n => ‖c‖^n) (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (summable_geometric_of_lt_one (norm_nonneg _) hc)
    intro n
    have cap (x : Torus) : ‖T n x‖ ≤ ‖c‖^n := by
      cases n with
      | zero => simp [T]
      | succ n =>
        dsimp only [T]; rw [norm_div,norm_pow,hn,Complex.norm_natCast]
        exact div_le_self (by positivity) (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
    simpa using integral_mono_of_nonneg (μ := torusHaar) (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const (‖c‖^n)) (ae_of_all _ cap)
  have power (n : ℕ) (x : Torus) : (fourier k x)^n=fourier ((n:ℤ)*k) x := by
    have h := character_nat n (k • x)
    simpa only [fourier_apply,mul_smul,one_zsmul] using h.symm
  have ichar (j : ℤ) (jz : j ≠ 0) : (∫ x : Torus,fourier j x ∂torusHaar)=0 := by
    have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ))) 0 j
    simpa only [if_neg jz.symm,fourierLp,ContinuousMap.inner_toLp,fourier_zero,ContinuousMap.one_apply,map_one,mul_one,one_mul] using h
  have iz (n : ℕ) : (∫ x,T n x ∂torusHaar)=0 := by
    cases n with
    | zero => simp [T]
    | succ n =>
      have id (x : Torus) : T (n+1) x=(c^(n+1)/(n+1:ℕ)) * fourier (((n+1:ℕ):ℤ)*k) x := by dsimp only [T]; rw [mul_pow,power]; ring
      simp_rw [id]; rw [integral_const_mul,ichar _ (mul_ne_zero (by positivity) hk),mul_zero]
  let f (x : Torus) := -Complex.log (1-c*fourier k x)
  have sum (x : Torus) : (∑' n,T n x)=f x := (Complex.hasSum_taylorSeries_neg_log ((hn x).trans_lt hc)).tsum_eq
  have i : (∫ x,f x ∂torusHaar)=0 := by simp_rw [← sum,← integral_tsum_of_summable_integral_norm hi hs,iz,tsum_zero]
  have it : Integrable f torusHaar := by
    have cont : Continuous f := by
      apply Continuous.neg
      apply Continuous.clog (continuous_const.sub (continuous_const.mul (fourier k).continuous))
      intro x
      apply Or.inl
      have h := (Complex.re_le_norm (c*fourier k x)).trans_lt ((hn x).trans_lt hc)
      simpa only [Pi.sub_apply,Pi.mul_apply,Complex.sub_re,Complex.one_re,sub_pos] using h
    exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have re := (integral_re it).trans (show (∫ x,f x ∂torusHaar).re=0 by rw [i]; rfl)
  change (∫ x,(f x).re ∂torusHaar)=0 at re
  simpa only [f,Complex.neg_re,Complex.log_re,integral_neg,neg_eq_zero] using re

theorem jensen_single_root {a : ℂ} (ha : ‖a‖ ≠ 1) :
    (∫ x : Torus,log ‖fourier 1 x-a‖ ∂torusHaar)=log (max 1 ‖a‖) := by
  rcases lt_or_gt_of_ne ha with small|big
  · have cancel (x : Torus) : fourier 1 x*fourier (-1) x=1 := by rw [← fourier_add]; norm_num [fourier_zero]
    have point (x : Torus) : ‖fourier 1 x-a‖=‖1-a*fourier (-1) x‖ := by
      rw [show fourier 1 x-a=fourier 1 x*(1-a*fourier (-1) x) by linear_combination a*cancel x,
        norm_mul,norm_character,one_mul]
    simp_rw [point]; rw [mean_log_small_character small _ (by decide),max_eq_left small.le,log_one]
  · have az : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans big))
    have ai : ‖a⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
    have nz (x : Torus) : 1-a⁻¹*fourier 1 x ≠ 0 := by
      intro h; have e := congrArg norm (sub_eq_zero.mp h); rw [norm_one,norm_mul,norm_character,mul_one] at e; linarith
    have point (x : Torus) : log ‖fourier 1 x-a‖=log ‖a‖+log ‖1-a⁻¹*fourier 1 x‖ := by
      rw [show fourier 1 x-a=(-a)*(1-a⁻¹*fourier 1 x) by field_simp; ring,norm_mul,norm_neg,log_mul (norm_ne_zero_iff.mpr az) (norm_ne_zero_iff.mpr (nz x))]
    have it := (((continuous_const.sub (continuous_const.mul (fourier (T := (1:ℝ)) 1).continuous)).norm.log
      (fun x => norm_ne_zero_iff.mpr (nz x))).integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _))
    simp_rw [point]; rw [integral_add (f := fun _ : Torus => log ‖a‖) (g := fun x => log ‖1-a⁻¹*fourier 1 x‖) (integrable_const _) it,mean_log_small_character ai _ (by decide),max_eq_right big.le]; simp

end Littlewood
