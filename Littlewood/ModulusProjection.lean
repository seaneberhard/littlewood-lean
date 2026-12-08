module

public import Littlewood.CharacterProjection
public import Littlewood.SingularLimit

@[expose] public section

/-! The conditional Jensen step in the diagram reduction. The base
function may have a pole and need not belong to L¹. Its change in
modulus is integrable. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate
namespace Littlewood

def normPhase (z : ℂ) : ℂ := conj z/(‖z‖:ℂ)

theorem normPhase_le (z : ℂ) : ‖normPhase z‖ ≤ 1 := by
  by_cases h : z=0
  · simp [h,normPhase]
  simp only [normPhase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h),le_refl]

private theorem normPhase_re (z : ℂ) : (normPhase z*z).re=‖z‖ := by
  by_cases h : z=0
  · simp [h]
  rw [normPhase,div_mul_eq_mul_div,mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have e : ((‖z‖^2:ℝ):ℂ)/(‖z‖:ℂ)=(‖z‖:ℂ) := by push_cast; field_simp [norm_ne_zero_iff.mpr h]
  rw [e]; rfl

theorem normPhase_lower (z v : ℂ) : (normPhase z*v).re ≤ ‖z+v‖-‖z‖ := by
  have bound : ‖normPhase z*(z+v)‖ ≤ ‖z+v‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (normPhase_le z)
  have one := (Complex.re_le_norm (normPhase z*(z+v))).trans bound
  rw [mul_add,Complex.add_re,normPhase_re] at one; linarith only [one]

theorem projected_norm_gain {d e ι : Type*} [Fintype d] [Fintype e]
    (M : d → e → ℤ) (mp : MeasurePreserving (torusMatrix M) (productHaar e) (productHaar d))
    (I : Finset ι) (a : ι → ℂ) (w : ι → e → ℤ)
    (off : ∀ i ∈ I,∀ c : d → ℤ,w i ≠ dualMatrix M c)
    (g : UnitAddTorus d → ℂ) (mg : Measurable g) :
    let V (x : UnitAddTorus e) := ∑ i ∈ I,a i*mFourier (w i) x
    let G (x : UnitAddTorus e) := g (torusMatrix M x)
    let δ (x : UnitAddTorus e) := ‖G x+V x‖-‖G x‖
    (0 ≤ ∫ x,δ x ∂productHaar e) ∧
      ((∫ x,δ x ∂productHaar e)=0 →
        ∀ᵐ x ∂productHaar e,δ x=(normPhase (G x)*V x).re) := by
  intro V G δ
  let h (z : UnitAddTorus d) := normPhase (g z)
  have hm : Measurable h := (Complex.continuous_conj.measurable.comp mg).div (Complex.measurable_ofReal.comp mg.norm)
  have hp : MemLp h 2 (productHaar d) := MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => normPhase_le _)
  let U := torusMatrix M
  let K := ∑ i ∈ I,‖a i‖
  have cu := torusMatrix_continuous M
  have vc : Continuous V := continuous_finsetSum _ (fun i _ => continuous_const.mul (mFourier (w i)).continuous)
  have hn (v : e → ℤ) (x : UnitAddTorus e) : ‖mFourier v x‖=1 := by simp [mFourier,norm_prod,fourier_apply,Circle.norm_coe]
  have cap (x) : ‖V x‖ ≤ K := (norm_sum_le ..).trans (sum_le_sum (fun i _ => by rw [norm_mul,hn,mul_one]))
  have hi (i : ι) : Integrable (fun x => mFourier (w i) x*h (U x)) (productHaar e) := by
    apply (MemLp.of_bound (p := 1) (((mFourier (w i)).continuous.measurable.mul (hm.comp cu.measurable)).aestronglyMeasurable) 1
      (.of_forall fun x => by change ‖mFourier (w i) x * h (U x)‖ ≤ 1; rw [norm_mul,hn,one_mul]; exact normPhase_le _)).integrable le_rfl
  have factor (x) : normPhase (G x)*V x=∑ i ∈ I,a i*(mFourier (w i) x*h (U x)) := by
    dsimp only [V,h,G,U]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have zero : (∫ x,normPhase (G x)*V x ∂productHaar e)=0 := by
    simp_rw [factor]; rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    apply sum_eq_zero; intro i hh; rw [integral_const_mul,off_lattice_mean_zero M mp _ (off i hh) h hp,mul_zero]
  have it : Integrable (fun x => normPhase (G x)*V x) (productHaar e) := by
    simp_rw [factor]; exact integrable_finsetSum _ fun i _ => (hi i).const_mul _
  have iz : (∫ x,(normPhase (G x)*V x).re ∂productHaar e)=0 := (integral_re it).trans (by rw [zero]; rfl)
  have gm : Measurable G := mg.comp cu.measurable
  have di : Integrable δ (productHaar e) := Integrable.mono' (integrable_const K)
    (((gm.add vc.measurable).norm.sub gm.norm).aestronglyMeasurable) (.of_forall fun x => by
      change |‖G x+V x‖-‖G x‖| ≤ K
      exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact cap x))
  have le (x : UnitAddTorus e) := normPhase_lower (G x) (V x)
  refine ⟨iz ▸ integral_mono it.re di le,?_⟩; intro eq
  have ri : Integrable (fun x => (normPhase (G x)*V x).re) (productHaar e) := it.re
  let f (x : UnitAddTorus e) := δ x-(normPhase (G x)*V x).re
  have fz : (∫ x,f x ∂productHaar e)=0 := by dsimp only [f]; rw [integral_sub di ri,eq,iz,sub_zero]
  have ae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => sub_nonneg.mpr (le x)) (di.sub ri)).mp fz
  exact ae.mono fun x hx => sub_eq_zero.mp hx

end Littlewood
