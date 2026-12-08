module

public import Littlewood.IntervalEnergy
public import Littlewood.EndpointMean

@[expose] public section

/-! An endpoint test for the interval equality case. The modulus of two
monomials in a single step coset depends only on z. Against a sheared
interval numerator its mean is exactly 16/π², strictly less than 2. -/
noncomputable section
open MeasureTheory Finset Real
namespace Littlewood

local instance measureChordProduct : MeasureSpace Torus := ⟨torusHaar⟩
local instance probabilityChordProduct : IsProbabilityMeasure (volume : Measure Torus) := inferInstanceAs (IsProbabilityMeasure torusHaar)

theorem integral_pullback {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (mp : MeasurePreserving f μ ν) {g : Y → E} (mg : AEStronglyMeasurable g ν) :
    (∫ x,g (f x) ∂μ)=∫ y,g y ∂ν := by
  have e := integral_map mp.measurable.aemeasurable (f := g) (by rw [mp.map_eq]; exact mg)
  rw [mp.map_eq] at e; exact e.symm

theorem chord_mean_frequency (k : ℤ) (hk : k ≠ 0) (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    (∫ x : Torus,‖a+b*fourier k x‖ ∂torusHaar)=4/π := by
  let F (x : Torus) := ‖a+b*fourier (-1) x‖
  have id (x : Torus) : F ((-k) • x)=‖a+b*fourier k x‖ := by simp [F,fourier_apply,smul_smul]
  have e := integral_pullback (Measure.measurePreserving_zsmul torusHaar (neg_ne_zero.mpr hk))
    (g := F) ((continuous_const.add (continuous_const.mul (fourier (-1)).continuous)).norm.aestronglyMeasurable)
  simp only [id] at e
  rw [e]; dsimp only [F]
  have phase := endpoint_phase_integral a b (fun x => x)
  rw [ha,hb] at phase
  simpa only [Complex.ofReal_one,one_mul] using phase.trans (by simpa only [Complex.ofReal_one,one_mul] using mean_unit_chord)

theorem chord_product (k d : ℤ) (hk : k ≠ 0) (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    let L (x : UnitAddTorus Bool) := ‖a+b*fourier k (x false)‖
    let W (x : UnitAddTorus Bool) := ‖1-fourier 1 ((Diagrams.shear d x) true)‖
    (∫ x,L x*W x ∂productHaar Bool)=(4/π)^2 := by
  intro L W
  let F (x : UnitAddTorus Bool) := ‖a+b*fourier k (x false)‖*‖1-fourier 1 (x true)‖
  have cf : Continuous F := ((continuous_const.add (continuous_const.mul ((fourier k).continuous.comp (continuous_apply false)))).norm).mul
    (continuous_const.sub ((fourier 1).continuous.comp (continuous_apply true))).norm
  have leftCoord (x : UnitAddTorus Bool) : Diagrams.shear d x false = x false := rfl
  have eq : (∫ x,L x*W x ∂productHaar Bool)=∫ x,F x ∂productHaar Bool := by
    simpa only [L,W,F,leftCoord] using
      integral_pullback (g := F) (Diagrams.shear_preserving d) cf.aestronglyMeasurable
  rw [eq]
  let f (i : Bool) (y : Torus) := if i then ‖1-fourier 1 y‖ else ‖a+b*fourier k y‖
  have sp (x : UnitAddTorus Bool) : F x=∏ i : Bool,f i (x i) := by simp [f,F,Fintype.prod_bool,mul_comm]
  have base : (∫ x : Torus,‖1-fourier 1 x‖ ∂torusHaar)=4/π := by
    simpa [sub_eq_add_neg] using chord_mean_frequency 1 (by decide) 1 (-1) (by simp) (by simp)
  simp_rw [sp]
  have product := integral_fintype_prod_eq_prod (E := fun _ : Bool => Torus) f (μ := fun _ => torusHaar)
  rw [Fintype.prod_bool] at product
  apply product.trans
  change (∫ x : Torus,‖1-fourier 1 x‖ ∂torusHaar)*(∫ x : Torus,‖a+b*fourier k x‖ ∂torusHaar)=_
  rw [base,chord_mean_frequency _ hk _ _ ha hb,pow_two]

theorem chord_product_lt_two : (4/π)^2 < (2:ℝ) := by
  rw [div_pow,div_lt_iff₀ (sq_pos_of_pos pi_pos)]
  nlinarith [pi_gt_three,sq_nonneg (π-3)]

end Littlewood
