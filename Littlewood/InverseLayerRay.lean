module

public import Littlewood.Outer
public import Littlewood.BoundaryRoot
public import Littlewood.ExcessLayer

@[expose] public section

/-! The rational functions of Lemma 2.34 after translation of their first
frequency to a nonnegative integer. A zero coefficient in a finite prefix is
allowed, so exceptional values of a parameter do not require reindexing. -/
noncomputable section
open MeasureTheory Real Finset
namespace Littlewood.InverseLayer

structure Series where
  freq : ℕ → ℕ
  coeff : ℕ → ℂ
  increasing : StrictMono freq
  cutoff : ℕ
  residue : ℂ
  nonzero : residue ≠ 0
  tail : ∀ k,cutoff ≤ k → coeff k=residue ∧ freq (k+1)=freq k+1

namespace Series

def numerator (R : Series) (N : ℕ) (z : Torus) : ℂ :=
  (1-fourier 1 z)*(∑ j ∈ range N,R.coeff j*fourier (R.freq j:ℤ) z)+
    R.residue*fourier (R.freq N:ℤ) z

def value (R : Series) (z : Torus) := R.numerator R.cutoff z/(1-fourier 1 z)

def layer (R : Series) (t : ℝ) := ∫ z : Torus,kernel ‖R.value z‖ t ∂torusHaar

def weight (R : Series) (t : ℝ) (z : Torus) := ‖1-fourier 1 z‖^2+‖R.numerator R.cutoff z‖^2/t^2

theorem numerator_continuous (R : Series) (N : ℕ) : Continuous (R.numerator N) :=
  ((continuous_const.sub (fourier 1).continuous).mul (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (fourier (R.freq j:ℤ)).continuous)).add (continuous_const.mul (fourier (R.freq N:ℤ)).continuous)

theorem numerator_stable (R : Series) {N : ℕ} (hn : R.cutoff ≤ N) (z : Torus) :
    R.numerator N z=R.numerator R.cutoff z := by
  induction N,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨e,d⟩ := R.tail n hn
    rw [← ih]; dsimp only [numerator]; rw [sum_range_succ,e,d,Nat.cast_add,Nat.cast_one,fourier_add]; ring

theorem value_measurable (R : Series) : Measurable R.value :=
  (R.numerator_continuous _).measurable.div (measurable_const.sub (fourier 1).continuous.measurable)

theorem weight_continuous (R : Series) (t : ℝ) : Continuous (R.weight t) :=
  ((continuous_const.sub (fourier 1).continuous).norm.pow 2).add (((R.numerator_continuous _).norm.pow 2).div_const _)

theorem weight_pos (R : Series) {t : ℝ} (tp : 0<t) (z : Torus) : 0<R.weight t z := by
  by_cases zero : 1-fourier 1 z=0
  · have ch : fourier 1 z=1 := (sub_eq_zero.mp zero).symm
    have atPole : R.numerator R.cutoff z=R.residue := by simp only [numerator,zero_mul,zero_add,character_nat,ch,sub_self,one_pow,mul_one]
    dsimp only [weight]; rw [zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,atPole]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr R.nonzero)) (sq_pos_of_pos tp)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr zero)) (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem layer_formula (R : Series) {t : ℝ} (tp : 0<t) :
    Integrable (fun z => kernel ‖R.value z‖ t) torusHaar ∧
      R.layer t=∫ z,log (R.weight t z) ∂torusHaar := by
  have wc := (R.weight_continuous t).log (fun z => (R.weight_pos tp z).ne')
  have wi := wc.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  obtain ⟨ci,cm⟩ := log_chord_integrable_mean
  have eq : (fun z => kernel ‖R.value z‖ t)=ᵐ[torusHaar]
      (fun z => log (R.weight t z)-2*log ‖1-fourier 1 z‖) := by
    filter_upwards [nonzero_character_ae] with z nz
    have cn := norm_ne_zero_iff.mpr nz
    have factor : R.weight t z=(1+(‖R.value z‖/t)^2)*‖1-fourier 1 z‖^2 := by
      dsimp only [weight,value]; rw [norm_div]; field_simp [cn,tp.ne']
    rw [factor,log_mul (by positivity) (pow_ne_zero 2 cn),log_pow]
    dsimp only [kernel]; norm_num
  refine ⟨(wi.sub (ci.const_mul 2)).congr eq.symm,?_⟩
  rw [layer,integral_congr_ae eq,integral_sub (f := fun z => log (R.weight t z)) (g := fun z => 2*log ‖1-fourier 1 z‖) wi (ci.const_mul 2),
    integral_const_mul,cm,mul_zero,sub_zero]

end Series

/-- A one-sided analytic multiplier with a prescribed continuous upper bound
on its modulus and a nearly extremal constant coefficient. -/
theorem outer_minorant (W : Torus → ℝ) (wc : Continuous W) (wp : ∀ z,0<W z) {ε : ℝ} (ep : 0<ε) :
    ∃ h : C(Torus,ℂ), (∀ k : ℤ,k<0 → fourierCoeff h k=0) ∧
      (∀ z,W z*‖h z‖^2 ≤ 1) ∧
      exp (-(∫ z,log (W z) ∂torusHaar)/2-ε) ≤ ‖fourierCoeff h 0‖ := by
  let F : C(Torus,ℝ) := ⟨fun z => -log (W z)/2-ε/2,((wc.log fun z => (wp z).ne').neg.div_const 2).sub continuous_const⟩
  obtain ⟨P,analytic,_,approx⟩ := real_boundary_approx F (half_pos ep)
  let h : C(Torus,ℂ) := ⟨boundary (fun z => Complex.exp (P z)),(Complex.continuous_exp.comp analytic.continuous).comp (fourier 1).continuous⟩
  have bounds (z : Torus) : -log (W z)/2-ε ≤ (boundary P z).re ∧ (boundary P z).re ≤ -log (W z)/2 := by
    have ab := abs_lt.mp (approx z)
    change - (ε/2)<(boundary P z).re-(-log (W z)/2-ε/2) ∧ _ at ab
    change _ ∧ (boundary P z).re-(-log (W z)/2-ε/2)<ε/2 at ab
    constructor <;> linarith only [ab.1,ab.2]
  have entire := Complex.differentiable_exp.comp analytic
  refine ⟨h,fun k hk => boundary_no_negative entire k hk,?_,?_⟩
  · intro z
    have modulus : ‖h z‖=exp (boundary P z).re := Complex.norm_exp _
    calc
      _ = exp (log (W z)+(boundary P z).re+(boundary P z).re) := by rw [exp_add,exp_add,exp_log (wp z),modulus]; ring
      _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [(bounds z).2])
  · have ci {E : Type} [NormedAddCommGroup E] {f : Torus → E} (c : Continuous f) :
        Integrable f torusHaar := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have pc : Continuous (boundary P) := analytic.continuous.comp (fourier 1).continuous
    have center : (∫ z : Torus,(boundary P z).re ∂torusHaar)=(P 0).re := by
      change (∫ z,RCLike.re (boundary P z) ∂torusHaar)=_
      rw [integral_re (ci pc),mean_boundary analytic]; rfl
    have lc := wc.log fun z => (wp z).ne'
    have bound := integral_mono (ci ((lc.neg.div_const 2).sub continuous_const)) (ci (Complex.continuous_re.comp pc)) (fun z => (bounds z).1)
    change (∫ z,-log (W z)/2-ε ∂torusHaar) ≤ ∫ z,(boundary P z).re ∂torusHaar at bound
    rw [integral_sub (f := fun z => -log (W z)/2) (g := fun _ => ε) (ci (lc.neg.div_const 2)) (integrable_const _),
      integral_div,integral_neg,integral_const,probReal_univ,one_smul,center] at bound
    have h0 : fourierCoeff h 0=Complex.exp (P 0) := by
      simp only [fourierCoeff,neg_zero,fourier_zero,one_smul]
      exact mean_boundary (G := fun z => Complex.exp (P z)) entire
    rw [h0,Complex.norm_exp]; exact exp_le_exp.mpr bound

end Littlewood.InverseLayer
