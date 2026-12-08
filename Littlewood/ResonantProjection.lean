module

public import Littlewood.ResonantSites
public import Littlewood.ModulusProjection

@[expose] public section

/-! Projecting the actual limiting counterexample to the subgroup of
the two endpoint characters gives a two-dimensional perturbation
with nonpositive excess. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped Classical
namespace Littlewood

def coreMatrix {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) (i : Bool) := M (.inl i)

def resonantSites {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) : Finset (DefectSite a b) :=
  univ.filter fun s => ∃ c : Bool → ℤ,M (.inr s)=dualMatrix (coreMatrix M) c

def siteCoordinates {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) (s : DefectSite a b) : Bool → ℤ :=
  if h : ∃ c : Bool → ℤ,M (.inr s)=dualMatrix (coreMatrix M) c then h.choose else 0

theorem coordinate_spec {a b r : ℕ} {M : DefectIndex a b → Fin r → ℤ} {s : DefectSite a b}
    (h : s ∈ resonantSites M) : M (.inr s)=dualMatrix (coreMatrix M) (siteCoordinates M s) := by
  have e := (mem_filter.mp h).2; rw [siteCoordinates,dif_pos e]; exact e.choose_spec

def siteWeight {a b : ℕ} : DefectSite a b → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

def resonantPolynomial {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) : C(UnitAddTorus Bool,ℂ) :=
  ∑ s ∈ resonantSites M,siteWeight s • mFourier (siteCoordinates M s)

def intervalModel (z : UnitAddTorus Bool) : ℂ := (1-fourier 1 (z true))/(1-fourier 1 (z false))

def resonantExcess {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) :=
  ∫ z : UnitAddTorus Bool,‖intervalModel z+resonantPolynomial M z‖-‖intervalModel z‖ ∂productHaar Bool

theorem coordinate_char {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ) (i : d) (x : UnitAddTorus e) :
    fourier 1 (torusMatrix M x i)=mFourier (M i) x := by
  classical
  rw [← mFourier_single (torusMatrix M x) i,torusMatrix_char]
  have id : (fun j => ∑ l,(Pi.single i (1:ℤ) : d → ℤ) l*M l j)=M i := by
    funext j; simp [Pi.single_apply,ite_mul]
  rw [id]

def offSites {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) := univ \ resonantSites M

def offSum {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) (x : UnitAddTorus (Fin r)) : ℂ :=
  ∑ s ∈ offSites M,siteWeight s*mFourier (M (.inr s)) x

def projectedModel {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ) (x : UnitAddTorus Bool) := intervalModel x+resonantPolynomial M x

theorem projection_decomposition {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ)
    (mp : MeasurePreserving (torusMatrix (coreMatrix M)) (productHaar (Fin r)) (productHaar Bool)) :
    let G (x : UnitAddTorus (Fin r)) := projectedModel M (torusMatrix (coreMatrix M) x)
    let gain := ∫ x,‖G x+offSum M x‖-‖G x‖ ∂productHaar (Fin r)
    0 ≤ gain ∧ (∫ x : UnitAddTorus (Fin r),defectIncrement (torusMatrix M x) ∂productHaar (Fin r))=resonantExcess M+gain := by
  intro G gain
  let B := coreMatrix M
  let u := torusMatrix B
  let R := resonantSites M
  let I := univ \ R
  let V (x : UnitAddTorus (Fin r)) := ∑ s ∈ I,siteWeight s*mFourier (M (.inr s)) x
  let g (z : UnitAddTorus Bool) := intervalModel z+resonantPolynomial M z
  have mb : Measurable intervalModel :=
    (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply true))).div
      (measurable_const.sub ((fourier 1).continuous.measurable.comp (measurable_pi_apply false)))
  have mg : Measurable g := mb.add (resonantPolynomial M).continuous.measurable
  have bound := (projected_norm_gain B mp I siteWeight (fun s => M (.inr s)) (fun s hs c eq =>
    (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _,c,eq⟩)) g mg).1
  change 0 ≤ ∫ x,‖g (u x)+V x‖-‖g (u x)‖ ∂productHaar (Fin r) at bound
  have split (x : UnitAddTorus (Fin r)) : defectCharacters a b (torusMatrix M x)=resonantPolynomial M (u x)+V x := by
    have res : resonantPolynomial M (u x)=∑ s ∈ R,siteWeight s*mFourier (M (.inr s)) x := by
      simp only [resonantPolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      apply sum_congr rfl; intro s hs; rw [torusMatrix_char,coordinate_spec hs]; rfl
    rw [res,show (∑ s ∈ R,siteWeight s*mFourier (M (.inr s)) x)+V x=∑ s : DefectSite a b,siteWeight s*mFourier (M (.inr s)) x by
      rw [add_comm]; exact sum_sdiff (subset_univ R)]
    rw [Fintype.sum_sum_type]
    simp only [defectCharacters,ContinuousMap.coe_mk,coordinate_char,siteWeight,Sum.elim_inl,Sum.elim_inr,
      one_mul,neg_one_mul,sum_neg_distrib,sub_eq_add_neg]
  let H (z : UnitAddTorus Bool) := ‖g z‖-‖intervalModel z‖
  have hi : Integrable H (productHaar Bool) :=
    Integrable.mono' (integrable_const ‖resonantPolynomial M‖) ((mg.norm.sub mb.norm).aestronglyMeasurable)
      (.of_forall fun z => by change |‖intervalModel z+resonantPolynomial M z‖-‖intervalModel z‖| ≤ _
                              exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact (resonantPolynomial M).norm_coe_le_norm z))
  have hI : Integrable (fun x => H (u x)) (productHaar (Fin r)) := (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have pull : resonantExcess M=∫ x,H (u x) ∂productHaar (Fin r) := by
    have e := integral_map mp.measurable.aemeasurable (f := H) (by rw [mp.map_eq]; exact hi.aestronglyMeasurable)
    rwa [mp.map_eq] at e
  have contV : Continuous V := continuous_finsetSum _ (fun s _ => continuous_const.mul (mFourier (M (.inr s))).continuous)
  have vu := mg.comp (torusMatrix_continuous B).measurable
  have iV : Integrable (fun x => ‖g (u x)+V x‖-‖g (u x)‖) (productHaar (Fin r)) :=
    Integrable.mono' (integrable_const ‖(⟨V,contV⟩ : C(_,ℂ))‖) (((vu.add contV.measurable).norm.sub vu.norm).aestronglyMeasurable)
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact (⟨V,contV⟩ : C(_,ℂ)).norm_coe_le_norm x))
  have row (x : UnitAddTorus (Fin r)) : defectIncrement (torusMatrix M x)=H (u x)+(‖g (u x)+V x‖-‖g (u x)‖) := by
    dsimp only [defectIncrement,normIncrement]; rw [split]
    change ‖intervalModel (u x)+(resonantPolynomial M (u x)+V x)‖-‖intervalModel (u x)‖=_
    rw [← add_assoc]; dsimp only [H,g]; ring
  refine ⟨bound,?_⟩
  simp_rw [row]; rw [integral_add hI iV,pull]; rfl

theorem resonant_excess_le {a b r : ℕ} (M : DefectIndex a b → Fin r → ℤ)
    (mp : MeasurePreserving (torusMatrix (coreMatrix M)) (productHaar (Fin r)) (productHaar Bool)) :
    resonantExcess M ≤ ∫ x : UnitAddTorus (Fin r),defectIncrement (torusMatrix M x) ∂productHaar (Fin r) := by
  obtain ⟨nonneg,eq⟩ := projection_decomposition M mp
  rw [eq]; exact le_add_of_nonneg_right nonneg

end Littlewood
