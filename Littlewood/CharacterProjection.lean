module

public import Littlewood.LimitTorus

@[expose] public section

/-! Orthogonality to every L² test depending on projected torus
coordinates. The frequency lattice is the integer span of the rows,
including when that lattice is not saturated. -/
noncomputable section
open UnitAddTorus Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace Littlewood

local instance : MeasureSpace Torus := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure Torus) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev productHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

def dualMatrix {d e : Type*} [Fintype d] (M : d → e → ℤ) (c : d → ℤ) (j : e) : ℤ := ∑ i,c i*M i j

private theorem pull_monomial {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ)
    (mp : MeasurePreserving (torusMatrix M) (productHaar e) (productHaar d)) (c : d → ℤ) :
    Lp.compMeasurePreserving (torusMatrix M) mp (mFourierLp 2 c)=mFourierLp 2 (dualMatrix M c) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (mFourierLp 2 c) mp,
    mp.quasiMeasurePreserving.ae (coeFn_mFourierLp 2 c),
    coeFn_mFourierLp 2 (dualMatrix M c)] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((torusMatrix_char M c x).trans h₃.symm))

theorem off_lattice_orthogonality {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ)
    (mp : MeasurePreserving (torusMatrix M) (productHaar e) (productHaar d))
    (w : e → ℤ) (off : ∀ c : d → ℤ,w ≠ dualMatrix M c) (f : UnitAddTorus d → ℂ)
    (hf : MemLp f 2 (productHaar d)) :
    (∫ x,conj (mFourier w x)*f (torusMatrix M x) ∂productHaar e)=0 := by
  classical
  let P : Lp ℂ 2 (productHaar d) →ₗᵢ[ℂ] Lp ℂ 2 (productHaar e) :=
    Lp.compMeasurePreservingₗᵢ ℂ (torusMatrix M) mp
  let T := (innerSL ℂ (mFourierLp 2 w)).comp P.toContinuousLinearMap
  have mono (c : d → ℤ) : T (mFourierLp 2 c)=0 := by
    change inner ℂ (mFourierLp 2 w) (Lp.compMeasurePreserving _ mp (mFourierLp 2 c))=0
    rw [pull_monomial,orthonormal_iff_ite.mp orthonormal_mFourier,if_neg (off c)]
  let F := hf.toLp f
  have hs := T.hasSum ((mFourierBasis (d := d)).hasSum_repr F)
  have vanish (i : d → ℤ) : T (((mFourierBasis (d := d)).repr F i) • mFourierBasis i)=0 := by
    rw [map_smul,coe_mFourierBasis,mono,smul_zero]
  simp only [vanish] at hs
  have z : T F=0 := hs.unique (hasSum_zero : HasSum (fun _ : d → ℤ => (0:ℂ)) 0)
  change inner ℂ (mFourierLp 2 w) (Lp.compMeasurePreserving _ mp F)=0 at z
  rw [L2.inner_def] at z
  apply Eq.trans _ z; apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp 2 w,Lp.coeFn_compMeasurePreserving F mp,mp.quasiMeasurePreserving.ae hf.coeFn_toLp]
    with x hw hp hf'
  change F (torusMatrix M x)=_ at hf'
  simp only [RCLike.inner_apply,hw,hp,Function.comp_apply,hf',mul_comm]

theorem off_lattice_mean_zero {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ)
    (mp : MeasurePreserving (torusMatrix M) (productHaar e) (productHaar d))
    (w : e → ℤ) (off : ∀ c : d → ℤ,w ≠ dualMatrix M c) (f : UnitAddTorus d → ℂ)
    (hf : MemLp f 2 (productHaar d)) :
    (∫ x,mFourier w x*f (torusMatrix M x) ∂productHaar e)=0 := by
  have h := off_lattice_orthogonality M mp (-w) (fun c h => off (-c) (by
    funext j; have e := congrFun h j
    simp only [dualMatrix,Pi.neg_apply,neg_mul,sum_neg_distrib] at e ⊢; omega)) f hf
  simpa only [mFourier_neg,Complex.conj_conj] using h

end Littlewood
