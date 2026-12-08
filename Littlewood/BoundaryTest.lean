module

public import Littlewood.CharacterProjection

@[expose] public section

/-! Two extremal Fourier coefficients in a string give a lower bound
of two for the modulus against a two-character test. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace
namespace Littlewood

local instance measureBoundaryTest : MeasureSpace Torus := ⟨AddCircle.haarAddCircle⟩
local instance probabilityBoundaryTest : IsProbabilityMeasure (volume : Measure Torus) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def charCoeff {e : Type*} [Fintype e] (t : e → ℤ) : C(UnitAddTorus e,ℂ) →ₗ[ℂ] ℂ :=
  ((innerSL ℂ (mFourierLp 2 t)).comp (ContinuousMap.toLp (E := ℂ) 2 (productHaar e) ℂ)).toLinearMap

theorem charCoeff_eq {e : Type*} [Fintype e] (t : e → ℤ) (f : C(UnitAddTorus e,ℂ)) :
    charCoeff t f=∫ x,conj (mFourier t x)*f x ∂productHaar e := by
  change @inner ℂ _ _ (ContinuousMap.toLp 2 (productHaar e) ℂ (mFourier t)) (ContinuousMap.toLp 2 (productHaar e) ℂ f)=_
  simp only [ContinuousMap.inner_toLp,mul_comm]

theorem charCoeff_mono {e : Type*} [Fintype e] (t u : e → ℤ) :
    charCoeff t (mFourier u)=if t=u then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_mFourier t u

def boundaryPolynomial {e ι : Type*} [Fintype e] (I : Finset ι) (a : ι → ℂ) (v : ι → e → ℤ) (z : e → ℤ) :
    C(UnitAddTorus e,ℂ) := ∑ s ∈ I,a s • (mFourier (v s)-mFourier (v s+z))

theorem boundaryPolynomial_eval {e ι : Type*} [Fintype e] (I : Finset ι) (a : ι → ℂ) (v : ι → e → ℤ) (z : e → ℤ)
    (x : UnitAddTorus e) : boundaryPolynomial I a v z x=(1-mFourier z x)*∑ s ∈ I,a s*mFourier (v s) x := by
  simp only [boundaryPolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,mFourier_add,mul_sum]
  apply sum_congr rfl; intro _ _; ring

theorem endpoint_coefficients {e ι : Type*} [Fintype e] (I : Finset ι) (a : ι → ℂ) (v : ι → e → ℤ) (z : e → ℤ)
    (i j : ι) (hi : i ∈ I) (hj : j ∈ I) (inj : Set.InjOn v I)
    (first : ∀ s ∈ I,v s+z ≠ v i) (last : ∀ s ∈ I,v s ≠ v j+z) :
    let P := boundaryPolynomial I a v z
    charCoeff (v i) P=a i ∧ charCoeff (v j+z) P= -a j := by
  intro P
  have co (t) : charCoeff t P=∑ s ∈ I,a s*((if t=v s then 1 else 0)-(if t=v s+z then 1 else 0)) := by
    simp only [P,boundaryPolynomial,map_sum,map_smul,map_sub,charCoeff_mono,smul_eq_mul]
  constructor
  · rw [co,sum_eq_single i]; simp [Ne.symm (first i hi)]
    · intro s hs ne
      simp [Ne.symm (first s hs),show v i ≠ v s from fun h => ne (inj hs hi h.symm)]
    · exact fun hn => (hn hi).elim
  · rw [co,sum_eq_single j]; simp [Ne.symm (last j hj)]
    · intro s hs ne
      simp [Ne.symm (last s hs),show v j ≠ v s from fun h => ne (inj hs hj h.symm)]
    · exact fun hn => (hn hj).elim

theorem two_coefficient_test {e : Type*} [Fintype e] (f : C(UnitAddTorus e,ℂ)) (i j : e → ℤ) (a b : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (ca : charCoeff i f=a) (cb : charCoeff j f=b) :
    2 ≤ ∫ x,‖a*mFourier i x+b*mFourier j x‖*‖f x‖ ∂productHaar e := by
  let g (k : e → ℤ) (x : UnitAddTorus e) := conj (mFourier k x)*f x
  have ig (k) : Integrable (g k) (productHaar e) :=
    ((Complex.continuous_conj.comp (mFourier k).continuous).mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let t (x : UnitAddTorus e) := conj (a*mFourier i x+b*mFourier j x)*f x
  have eq (x : UnitAddTorus e) : t x=conj a*g i x+conj b*g j x := by simp only [t,g,map_add,map_mul]; ring
  have total : (∫ x,t x ∂productHaar e)=2 := by
    simp_rw [eq]; rw [integral_add ((ig i).const_mul _) ((ig j).const_mul _),integral_const_mul,integral_const_mul,
      ← show charCoeff i f=∫ x,g i x ∂productHaar e from charCoeff_eq ..,← show charCoeff j f=∫ x,g j x ∂productHaar e from charCoeff_eq ..,
      ca,cb,Complex.conj_mul',Complex.conj_mul',ha,hb]; norm_num
  have le := norm_integral_le_integral_norm (μ := productHaar e) t
  rw [total,show ‖(2:ℂ)‖=2 by norm_num] at le
  simpa only [t,norm_mul,Complex.norm_conj] using le

end Littlewood
