module

public import Littlewood.PolynomialMahler
public import Littlewood.MahlerAddition

@[expose] public section

/-! The two-term formula of Definition 2.30 and Proposition 2.31(c).
T is t², the variable in the logarithmic derivative. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
namespace Littlewood
open Diagrams.Quadrature

def twoTerm (T a b : ℝ) := (T+a^2+b^2+√((T+(a+b)^2)*(T+(a-b)^2)))/2

theorem twoTerm_root (T a b : ℝ) : twoTerm T a b=largeRoot (T+a^2+b^2) ((a*b)^2) := by
  unfold twoTerm largeRoot
  rw [show (T+(a+b)^2)*(T+(a-b)^2)=(T+a^2+b^2)^2-4*(a*b)^2 by ring]

private theorem twoTerm_at_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : twoTerm 0 a b=(max a b)^2 := by
  simp only [twoTerm,zero_add,sqrt_mul (sq_nonneg (a+b)),sqrt_sq_eq_abs,abs_of_nonneg (add_nonneg ha hb)]
  rcases le_total b a with h|h
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring

theorem twoTerm_sqrt_sum {T a b : ℝ} (hT : 0 ≤ T) :
    √(twoTerm T a b)=(√(T+(a+b)^2)+√(T+(a-b)^2))/2 := by
  have p := add_nonneg hT (sq_nonneg (a+b))
  have m := add_nonneg hT (sq_nonneg (a-b))
  have eq : twoTerm T a b=((√(T+(a+b)^2)+√(T+(a-b)^2))/2)^2 := by
    dsimp only [twoTerm]; rw [sqrt_mul p]; nlinarith only [sq_sqrt p,sq_sqrt m]
  rw [eq,sqrt_sq (by positivity)]

theorem twoTerm_sqrt_plus_minus {T a b : ℝ} (hT : 0 ≤ T) (hy : 0<twoTerm T a b) :
    √(twoTerm T a b)+a*b/√(twoTerm T a b)=√(T+(a+b)^2) ∧
    √(twoTerm T a b)-a*b/√(twoTerm T a b)=√(T+(a-b)^2) := by
  let P := √(T+(a+b)^2)
  let M := √(T+(a-b)^2)
  have p : P^2=T+(a+b)^2 := sq_sqrt (add_nonneg hT (sq_nonneg _))
  have m : M^2=T+(a-b)^2 := sq_sqrt (add_nonneg hT (sq_nonneg _))
  have root : √(twoTerm T a b)=(P+M)/2 := twoTerm_sqrt_sum hT
  have pos : 0<P+M := by have := sqrt_pos.mpr hy; linarith only [root,this]
  rw [root]; constructor <;> change _=_ <;> field_simp [pos.ne'] <;> nlinarith only [p,m]

theorem twoTerm_geometric_mean {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    geometricMean torusHaar (fun x : Torus => T+‖(a:ℂ)+b*fourier 1 x‖^2)=twoTerm T a b := by
  classical
  let f (x : Torus) := T+‖(a:ℂ)+b*fourier 1 x‖^2
  let S := T+a^2+b^2
  let c : ℂ := (a*b:ℝ)
  have cn : ‖c‖=a*b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hb)]
  have eval (x : Torus) : affineLaurent S c (fourier 1 x)=(f x:ℂ) := by
    dsimp only [f,S,c]; rw [Complex.ofReal_add,linear_square _ _ _ (norm_character ..)]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,Complex.conj_ofReal,affineLaurent]
    push_cast; simp only [map_mul,Complex.conj_ofReal]; ring
  by_cases strict : 2*‖c‖<S
  · have pos (x) : 0<f x := by
      by_cases t : 0<T
      · exact add_pos_of_pos_of_nonneg t (sq_nonneg _)
      have tz := le_antisymm (le_of_not_gt t) hT
      have nz : (a:ℂ)+b*fourier 1 x ≠ 0 := by
        intro z; have v := congrArg norm (eq_neg_of_add_eq_zero_left z)
        rw [norm_neg,norm_mul,norm_character,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at v
        rw [cn] at strict; dsimp only [S] at strict; rw [v,tz] at strict; nlinarith only [strict]
      exact add_pos_of_nonneg_of_pos hT (pow_pos (norm_pos_iff.mpr nz) _)
    have cont : Continuous f := continuous_const.add ((continuous_const.add (continuous_const.mul (fourier 1).continuous)).norm.pow 2)
    have good : finiteLog torusHaar f := ⟨Eventually.of_forall pos,(cont.log fun x => (pos x).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
    have id (x) : ‖affineLaurent S c (fourier 1 x)‖=f x := by rw [eval,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos x)]
    change geometricMean torusHaar f=_; rw [geometricMean,if_pos good]; simp_rw [← id]; rw [log_affine_mean strict,cn,← twoTerm_root]
    apply exp_log; dsimp only [twoTerm]; have ss : 0<S := (by positivity : 0 ≤ 2*‖c‖).trans_lt strict
    change 0<(S+_)/2; positivity
  · rw [cn] at strict
    have h : T+(a-b)^2 ≤ 0 := by dsimp only [S] at strict; nlinarith only [le_of_not_gt strict]
    have tz : T=0 := by linarith only [h,hT,sq_nonneg (a-b)]
    have ab : a=b := by nlinarith only [h,hT,sq_nonneg (a-b)]
    subst T; subst b; rw [twoTerm_at_zero ha ha,max_self]
    by_cases az : a=0
    · subst a; simp [geometricMean,finiteLog,NeZero.ne torusHaar]
    have ap := lt_of_le_of_ne ha (Ne.symm az)
    obtain ⟨nz,integ,mean⟩ := circle_root (-1)
    let g (x : Torus) := ‖(a:ℂ)+a*fourier 1 x‖^2
    have id (x : Torus) : g x=a^2*‖fourier 1 x-(-1)‖^2 := by
      dsimp only [g]; rw [show (a:ℂ)+a*fourier 1 x=(a:ℂ)*(fourier 1 x-(-1)) by ring,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    have gp : ∀ᵐ x ∂torusHaar,0<g x := nz.mono fun x hx => (id x).symm ▸ mul_pos (pow_pos ap 2) (pow_pos (norm_pos_iff.mpr hx) 2)
    have logs : (fun x => log (g x)) =ᵐ[torusHaar] fun x => log (a^2)+2*log ‖fourier 1 x-(-1)‖ := by
      filter_upwards [nz] with x hx
      rw [id,log_mul (pow_ne_zero _ az) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),log_pow ‖fourier 1 x-(-1)‖]; norm_num
    have good : finiteLog torusHaar g := ⟨gp,((integrable_const _).add (integ.const_mul 2)).congr logs.symm⟩
    simp only [zero_add]; change geometricMean torusHaar g=_; rw [geometricMean,if_pos good,integral_congr_ae logs,
      integral_add (integrable_const _) (integ.const_mul 2),integral_const_mul,mean,norm_neg,norm_one,max_self,log_one]
    simp only [integral_const,probReal_univ,one_smul,mul_zero,add_zero,exp_log (pow_pos ap 2)]

end Littlewood
