module

public import Littlewood.InverseLayerIntegral
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

/-! An explicit lower bound for the integral above scale one, obtained by
cutting the inverse-layer area at an arbitrary positive logarithmic height. -/
noncomputable section
open MeasureTheory Real Set Filter Finset
open scoped Topology
namespace Littlewood.InverseLayer

def cutTime (r : ℝ) := -2*log r
def cutSlope (r : ℝ) := log (1+r)-log (1-r)
def poleCost (b : ℝ) := ∫ t in Ioc (0:ℝ) 1,poleLayer b t

theorem cutTime_pos {r : ℝ} (rp : 0 < r) (rl : r < 1) : 0 < cutTime r := by
  dsimp [cutTime]; linarith only [log_neg rp rl]

theorem pole_nonneg {b u : ℝ} (bn : 0 ≤ b) (up : 0 < u) : 0 ≤ poleHeight b u :=
  div_nonneg bn (mul_nonneg (by norm_num) (sinh_pos_iff.mpr (half_pos up)).le)

private theorem pole_as_exp (b u : ℝ) : poleHeight b u=b*(exp (-u/2)/(1-exp (-u/2)^2)) := by
  let x := exp (-u/2)
  have xn : x ≠ 0 := (exp_pos _).ne'
  have e : exp (u/2)=x⁻¹ := by dsimp [x]; rw [show -u/2= -(u/2) by ring,exp_neg,inv_inv]
  unfold poleHeight; rw [sinh_eq,e,show exp (-(u/2))=x by dsimp only [x]; congr 1; ring]
  change b/(2*((x⁻¹-x)/2))=b*(x/(1-x^2))
  by_cases z : x^2=1
  · have xp : 0<x := exp_pos _; have e : x=1 := by nlinarith only [z,xp]
    simp [e]
  · have nz : x⁻¹-x ≠ 0 := by
      intro e; have e' := congrArg (fun a : ℝ => a*x) e; field_simp [xn] at e'; apply z; linarith only [e']
    field_simp [xn,nz,sub_ne_zero.mpr (Ne.symm z)]

theorem pole_tail {r : ℝ} (rp : 0 < r) (rl : r < 1) (b : ℝ) :
    IntegrableOn (poleHeight b) (Ioi (cutTime r)) ∧
      (∫ u in Ioi (cutTime r),poleHeight b u)=b*cutSlope r := by
  let x (u : ℝ) := exp (-u/2)
  let f (u : ℝ) := log (1-x u)-log (1+x u)
  have up := cutTime_pos rp rl
  have deriv (u : ℝ) (hu : u ∈ Ici (cutTime r)) : HasDerivAt f (poleHeight 1 u) u := by
    have pos := up.trans_le hu
    have xl : x u < 1 := exp_lt_one_iff.mpr (by linarith)
    have xp : 0 < x u := exp_pos _
    have dx : HasDerivAt x (x u*(-1/2)) u := by
      simpa only [x,Pi.neg_apply,id_eq] using (((hasDerivAt_id u).neg.div_const 2).exp)
    have v := ((dx.const_sub 1).log (sub_pos.mpr xl).ne').sub ((dx.const_add 1).log (by positivity : 1+x u ≠ 0))
    convert v using 1
    rw [pole_as_exp]; change 1*(x u/(1-x u^2))=_
    have ne : 1-x u^2 ≠ 0 := by nlinarith only [mul_pos (sub_pos.mpr xl) (show 0<1+x u by positivity)]
    field_simp [ne,(sub_pos.mpr xl).ne']; ring
  have limx : Tendsto x atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    exact (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).congr (fun u => by dsimp; ring)
  have lim : Tendsto f atTop (𝓝 0) := by
    have l := ((tendsto_const_nhds (x := (1:ℝ))).sub limx).log (by norm_num)
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add limx).log (by norm_num)
    simpa only [sub_zero,add_zero,sub_self] using l.sub h
  have nn (u : ℝ) (hu : u ∈ Ioi (cutTime r)) := pole_nonneg zero_le_one (up.trans hu)
  have i := integrableOn_Ioi_deriv_of_nonneg' deriv nn lim
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' deriv nn lim
  have e : poleHeight b=fun u => b*poleHeight 1 u := by funext u; unfold poleHeight; ring
  rw [e,integral_const_mul]; refine ⟨i.const_mul b,?_⟩
  have xx : x (cutTime r)=r := by dsimp [x,cutTime]; rw [show -(-2*log r)/2=log r by ring,exp_log rp]
  rw [h]; dsimp only [f,cutSlope]; rw [xx]; ring

private theorem min_pole_integrable {b : ℝ} (bn : 0 ≤ b) :
    IntegrableOn (fun u => min 1 (poleHeight b u)) (Ioi 0) := by
  have g : Measurable (fun u => min 1 (poleHeight b u)) := by unfold poleHeight; fun_prop
  let U := cutTime (1/2)
  have up : 0<U := cutTime_pos (by norm_num) (by norm_num)
  rw [← Ioc_union_Ioi_eq_Ioi up.le]; apply IntegrableOn.union
  · apply (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioc (0:ℝ) U) (by simp)).mono' g.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) U) measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (pole_nonneg bn hu.1))]; exact min_le_left ..
  · apply (pole_tail (by norm_num : 0 < (1/2:ℝ)) (by norm_num) b).1.mono' g.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi U) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (pole_nonneg bn (up.trans hu)))]; exact min_le_right ..

theorem poleCost_area {b : ℝ} (bn : 0 ≤ b) :
    poleCost b=∫ u in Ioi (0:ℝ),min 1 (poleHeight b u) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have g : Measurable (fun u => min 1 (poleHeight b u)) := by unfold poleHeight; fun_prop
  have nn : 0 ≤ᵐ[μ] (fun u => min 1 (poleHeight b u)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => le_min zero_le_one (pole_nonneg bn hu)
  rw [(min_pole_integrable bn).integral_eq_integral_Ioc_meas_le nn (.of_forall (fun u => min_le_left ..))]
  apply setIntegral_congr_fun measurableSet_Ioc; intro t ht
  have e : {u | t ≤ min 1 (poleHeight b u)} ∩ Ioi (0:ℝ)=Ioc 0 (poleLayer b t) := by
    ext u; change (t ≤ min 1 (poleHeight b u) ∧ 0 < u) ↔ (0 < u ∧ u ≤ poleLayer b t)
    constructor
    · rintro ⟨h,up⟩; exact ⟨up,(pole_inverse up ht.1).mp ((le_min_iff.mp h).2)⟩
    · rintro ⟨up,h⟩; exact ⟨le_min ht.2 ((pole_inverse up ht.1).mpr h),up⟩
  have pn : 0 ≤ poleLayer b t := mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (div_nonneg bn (by linarith only [ht.1])))
  change poleLayer b t=(volume.restrict (Ioi (0:ℝ))).real {u | t ≤ min 1 (poleHeight b u)}
  rw [measureReal_restrict_apply (measurableSet_le measurable_const g),e,Real.volume_real_Ioc_of_le pn,sub_zero]

theorem poleCost_upper {r b : ℝ} (rp : 0 < r) (rl : r < 1) (bn : 0 ≤ b) :
    poleCost b ≤ cutTime r+b*cutSlope r := by
  have up := (cutTime_pos rp rl).le
  have ii := min_pole_integrable bn
  have a := ii.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) (cutTime r) ⊆ Ioi 0)
  have c := ii.mono_set (Ioi_subset_Ioi up)
  rw [poleCost_area bn,← Ioc_union_Ioi_eq_Ioi up,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a c]
  apply add_le_add
  · have h := integral_mono (g := fun _ => (1:ℝ)) a (integrableOn_const (by simp)) (fun u => min_le_left ..)
    simpa only [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le up,sub_zero] using h
  · rw [← (pole_tail rp rl b).2]; exact integral_mono c (pole_tail rp rl b).1 (fun _ => min_le_right ..)

def rowFactor (U : ℝ) (j : ℕ) := ∫ u in Ioc (0:ℝ) U,exp (-((j:ℝ)+1/2)*u)

theorem rowFactor_nonneg (U : ℝ) (j : ℕ) : 0 ≤ rowFactor U j := integral_nonneg (fun _ => (exp_pos _).le)

theorem rowFactor_first {r : ℝ} (rp : 0 < r) (rl : r < 1) : rowFactor (cutTime r) 0=2*(1-r) := by
  rw [rowFactor,← intervalIntegral.integral_of_le (cutTime_pos rp rl).le]
  norm_num only [Nat.cast_zero,zero_add]
  rw [intervalIntegral.integral_comp_mul_left (f := exp) (by norm_num : -(1/2:ℝ) ≠ 0),integral_exp]
  rw [show -(1/2:ℝ)*cutTime r=log r by dsimp [cutTime]; ring,exp_log rp]; simp; ring

/-- A finite sum controls the excess above scale one. Both divergent inverse
layers have already been subtracted. -/
theorem Series.tail_lower (R : Series) {r : ℝ} (rp : 0 < r) (rl : r < 1) :
    (∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*rowFactor (cutTime r) j)+
      poleCost ‖R.residue‖-cutTime r-‖R.residue‖*cutSlope r ≤
      ∫ t in Ioi (1:ℝ),R.layer t-poleLayer ‖R.residue‖ t := by
  let U := cutTime r
  let b := ‖R.residue‖
  let H := R.height
  let B := poleHeight b
  let m (u : ℝ) := min 1 (B u)
  let D (u : ℝ) := max (H u-1) 0-max (B u-1) 0
  have up : 0<U := cutTime_pos rp rl
  have di : IntegrableOn (fun u => H u-B u) (Ioi 0) := by
    exact (integrable_finsetSum _ (fun (j:ℕ) _ => (integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/2)) (neg_lt_zero.mpr (by positivity)) 0).const_mul (‖R.coeff j‖-b))).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => (R.height_difference hu).symm)
  have dm : Measurable D := by dsimp only [D,H,B,height,mass,prefixMass,poleHeight]; fun_prop
  have id' : IntegrableOn D (Ioi 0) := by
    apply di.norm.mono' dm.aestronglyMeasurable
    apply ae_of_all; intro u
    change |max (H u-1) 0-max (B u-1) 0| ≤ |H u-B u|
    grind [abs_le,le_abs_self,neg_le_abs]
  have mi : IntegrableOn m (Ioi 0) := min_pole_integrable (norm_nonneg _)
  have small : Ioc (0:ℝ) U ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have big := Ioi_subset_Ioi up.le
  have split {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) : (∫ u in Ioi (0:ℝ),f u)=
      (∫ u in Ioc 0 U,f u)+∫ u in Ioi U,f u := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set small) (i.mono_set big),Ioc_union_Ioi_eq_Ioi up.le]
  have hs : (∫ u in Ioc 0 U,(H u-B u)-1) ≤ ∫ u in Ioc 0 U,D u-m u := by
    apply integral_mono ((di.mono_set small).sub (integrableOn_const (by simp))) ((id'.mono_set small).sub (mi.mono_set small))
    intro u; change H u-B u-1 ≤ max (H u-1) 0-max (B u-1) 0-min 1 (B u)
    rcases le_total (B u) 1 with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),min_eq_right l]; linarith only [le_max_left (H u-1) 0]
    · rw [max_eq_left (sub_nonneg.mpr l),min_eq_left l]; linarith only [le_max_left (H u-1) 0]
  have hl : (∫ u in Ioi U,-B u) ≤ ∫ u in Ioi U,D u-m u := by
    apply integral_mono (pole_tail rp rl b).1.neg ((id'.mono_set big).sub (mi.mono_set big))
    intro u; change -B u ≤ max (H u-1) 0-max (B u-1) 0-min 1 (B u)
    rcases le_total (B u) 1 with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),min_eq_right l]; linarith only [le_max_right (H u-1) 0]
    · rw [max_eq_left (sub_nonneg.mpr l),min_eq_left l]; linarith only [le_max_right (H u-1) 0]
  have sum : (∫ u in Ioc 0 U,H u-B u)=∑ j ∈ range R.cutoff,(‖R.coeff j‖-b)*rowFactor U j := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hu => R.height_difference hu.1),integral_finsetSum]
    · simp only [integral_const_mul,rowFactor,b]
    · intro j _; exact ((integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/2)) (neg_lt_zero.mpr (by positivity)) 0).mono_set small).const_mul _
  rw [integral_sub (f := fun u => H u-B u) (g := fun _ => 1) (di.mono_set small) (integrableOn_const (by simp)),setIntegral_const,
    smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le up.le,sub_zero,sum] at hs
  rw [integral_neg,(pole_tail rp rl b).2] at hl
  have total := split (id'.sub mi)
  change (∫ u in Ioi (0:ℝ),D u-m u)=(∫ u in Ioc 0 U,D u-m u)+∫ u in Ioi U,D u-m u at total
  rw [integral_sub id' mi] at total
  have cost : poleCost b=∫ u in Ioi (0:ℝ),m u := poleCost_area (norm_nonneg _)
  have lower : (∫ u in Ioi (0:ℝ),D u) ≤ _ := R.integrated_lower (h := 1) zero_le_one
  change (∑ j ∈ range R.cutoff,(‖R.coeff j‖-b)*rowFactor U j)+poleCost b-U-b*cutSlope r ≤ _
  linarith only [cost,hs,hl,total,lower]

end Littlewood.InverseLayer
