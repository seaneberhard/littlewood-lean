module

public import Littlewood.InverseLayerArea

@[expose] public section

/-! Relative layer integrals of an eventually constant ray and the reference
pole with the same residue. Only the finitely many exceptional coefficients
contribute to the full integral lower bound. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace Littlewood.InverseLayer

/-- The inverse layer of a pole of residue norm b, in logarithmic coordinates. -/
def poleHeight (b u : ℝ) := b/(2*sinh (u/2))

def poleLayer (b t : ℝ) := 2*arsinh (b/(2*t))

def pole (a : ℂ) (z : Torus) := a/(1-fourier 1 z)

theorem pole_layer (a : ℂ) {t : ℝ} (tp : 0 < t) :
    Integrable (fun z => kernel ‖pole a z‖ t) torusHaar ∧
      (∫ z,kernel ‖pole a z‖ t ∂torusHaar)=poleLayer ‖a‖ t := by
  have s := Diagrams.chord_slice (s := ‖a‖/t) (div_nonneg (norm_nonneg _) tp.le)
  have e (z : Torus) : kernel ‖pole a z‖ t=log (1+(‖a‖/t/‖1-fourier 1 z‖)^2) := by
    unfold kernel pole; rw [norm_div]; ring
  simp_rw [e]; refine ⟨s.1,s.2.trans ?_⟩; unfold poleLayer; congr 2; ring

theorem pole_inverse {b t u : ℝ} (up : 0 < u) (tp : 0 < t) :
    t ≤ poleHeight b u ↔ u ≤ poleLayer b t := by
  have sp := sinh_pos_iff.mpr (half_pos up)
  rw [poleHeight,poleLayer,le_div_iff₀ (by positivity),show (u ≤ 2*arsinh (b/(2*t))) ↔ (u/2 ≤ arsinh (b/(2*t))) by constructor <;> intro h <;> linarith,
    ← sinh_le_sinh (x := u/2) (y := arsinh (b/(2*t))),sinh_arsinh,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

namespace Series

def height (R : Series) (u : ℝ) := exp (-u/2)*R.mass (exp (-u))

theorem height_lower (R : Series) {u t : ℝ} (up : 0 < u) (tp : 0 < t) (h : t ≤ R.height u) : u ≤ R.layer t := by
  have root : √(exp (-u))=exp (-u/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (exp_pos _).le).mp
    rw [sq_sqrt (exp_pos _).le,pow_two,← exp_add]; congr 1; ring
  simpa only [log_exp,neg_neg] using R.layer_lower (exp_pos (-u)) (exp_lt_one_iff.mpr (neg_lt_zero.mpr up)) tp (root ▸ h)

theorem height_difference (R : Series) {u : ℝ} (up : 0 < u) :
    R.height u-poleHeight ‖R.residue‖ u =
      ∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*exp (-((j:ℝ)+1/2)*u) := by
  let p := exp (-u)
  let r := exp (-u/2)
  have pl : p < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr up)
  have rn : r ≠ 0 := (exp_pos _).ne'
  have sq : r*r=p := by dsimp [r,p]; rw [← exp_add]; congr 1; ring
  have inv : exp (u/2)=r⁻¹ := by dsimp [r]; rw [show -u/2= -(u/2) by ring,exp_neg,inv_inv]
  have poleEq : poleHeight ‖R.residue‖ u=r*(‖R.residue‖/(1-p)) := by
    unfold poleHeight; rw [sinh_eq,inv,show exp (-(u/2))=r by dsimp [r]; congr 1; ring,← sq]
    field_simp [rn,sub_ne_zero.mpr pl.ne',show 1-r*r ≠ 0 by rw [sq]; exact sub_ne_zero.mpr pl.ne']
  have ex (j : ℕ) : exp (-((j:ℝ)+1/2)*u)=r*p^j := by
    dsimp [r,p]; rw [← exp_nat_mul,← exp_add]; congr 1; ring
  simp_rw [ex]; rw [poleEq]
  change r*(prefixMass R.coeff p R.cutoff+‖R.residue‖*p^R.cutoff/(1-p))-_ = _
  have geom : (∑ j ∈ range R.cutoff,p^j)*(1-p)=1-p^R.cutoff := by
    linarith only [geom_sum_mul p R.cutoff]
  have eq : ∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*(r*p^j) =
      r*(prefixMass R.coeff p R.cutoff-‖R.residue‖*(∑ j ∈ range R.cutoff,p^j)) := by
    unfold prefixMass; rw [mul_sub,mul_sum,← mul_assoc,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro j _; ring
  rw [eq,← mul_sub]; congr 1; field_simp [sub_ne_zero.mpr pl.ne']; linear_combination ‖R.residue‖*geom

theorem norm_difference_integrable (R : Series) :
    Integrable (fun z => ‖R.value z‖-‖pole R.residue z‖) torusHaar := by
  have pm : Measurable (pole R.residue) := measurable_const.div (measurable_const.sub (fourier 1).continuous.measurable)
  apply (integrable_const (μ := torusHaar) (∑ j ∈ range R.cutoff,‖R.coeff j‖)).mono' (R.value_measurable.norm.sub pm.norm).aestronglyMeasurable
  filter_upwards [nonzero_character_ae] with z nz
  let S := ∑ j ∈ range R.cutoff,R.coeff j*fourier (R.freq j:ℤ) z
  let V := fourier (R.freq R.cutoff:ℤ) z*pole R.residue z
  have v : ‖V‖=‖pole R.residue z‖ := by dsimp only [V]; rw [norm_mul,norm_character,one_mul]
  have e : R.value z=S+V := by dsimp only [value,numerator,S,V,pole]; field_simp [nz]
  change ‖‖R.value z‖-‖pole R.residue z‖‖ ≤ _
  rw [Real.norm_eq_abs,e,← v]
  apply (abs_norm_sub_norm_le (S+V) V).trans
  rw [add_sub_cancel_right]
  exact (norm_sum_le ..).trans_eq (by simp)

theorem layer_difference (R : Series) :
    let d := fun t => R.layer t-poleLayer ‖R.residue‖ t
    IntegrableOn d (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ),d t)=π*∫ z,‖R.value z‖-‖pole R.residue z‖ ∂torusHaar := by
  intro d
  have pm : Measurable (pole R.residue) := measurable_const.div (measurable_const.sub (fourier 1).continuous.measurable)
  obtain ⟨full,mean⟩ := integrated_kernel_difference R.value (pole R.residue) R.value_measurable pm R.norm_difference_integrable
  have eq : d=ᵐ[volume.restrict (Ioi 0)] (fun t => ∫ z,kernel ‖R.value z‖ t-kernel ‖pole R.residue z‖ t ∂torusHaar) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t tp
    change R.layer t-poleLayer ‖R.residue‖ t=_
    rw [← (pole_layer R.residue tp).2,integral_sub (R.layer_formula tp).1 (pole_layer R.residue tp).1]; rfl
  exact ⟨full.integral_prod_right.congr eq.symm,(integral_congr_ae eq).trans mean⟩

theorem integrated_lower (R : Series) {h : ℝ} (hn : 0 ≤ h) :
    (∫ u in Ioi (0:ℝ),max (R.height u-h) 0-max (poleHeight ‖R.residue‖ u-h) 0) ≤
      ∫ t in Ioi h,R.layer t-poleLayer ‖R.residue‖ t := by
  have fm : Measurable R.height := by unfold height mass prefixMass; fun_prop
  have gm : Measurable (poleHeight ‖R.residue‖) := by unfold poleHeight; fun_prop
  have di : IntegrableOn (fun u => R.height u-poleHeight ‖R.residue‖ u) (Ioi 0) := by
    have e := integrable_finsetSum (range R.cutoff) (fun (j:ℕ) _ =>
      (integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/2)) (neg_lt_zero.mpr (by positivity)) 0).const_mul (‖R.coeff j‖-‖R.residue‖))
    exact e.congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (R.height_difference hu).symm)
  apply relative_area fm gm di hn (R.layer_difference.1.mono_set (Ioi_subset_Ioi hn))
  · exact fun _ _ => integral_nonneg fun _ => kernel_nonneg ..
  · exact fun _ _ up tp => R.height_lower up (hn.trans_lt tp)
  · exact fun _ _ up tp => pole_inverse up (hn.trans_lt tp)
  · exact fun _ tp => mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (div_nonneg (norm_nonneg _) (by linarith)))

/-- The renormalized L¹ estimate, Lemma 2.34(iv). -/
theorem weighted_coefficients_le_excess (R : Series) :
    ∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)/((j:ℝ)+1/2) ≤
      π*∫ z,‖R.value z‖-‖pole R.residue z‖ ∂torusHaar := by
  have h := R.integrated_lower (h := 0) le_rfl
  rw [R.layer_difference.2] at h
  have pt (u : ℝ) (up : 0 < u) : max (R.height u-0) 0-max (poleHeight ‖R.residue‖ u-0) 0=
      ∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*exp (-((j:ℝ)+1/2)*u) := by
    have hn : 0 ≤ R.height u := mul_nonneg (exp_pos _).le (R.mass_pos (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr up))).le
    have pn : 0 ≤ poleHeight ‖R.residue‖ u := div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (sinh_pos_iff.mpr (half_pos up)).le)
    rw [sub_zero,sub_zero,max_eq_left hn,max_eq_left pn,R.height_difference up]
  have int (j : ℕ) := (integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/2)) (neg_lt_zero.mpr (by positivity)) 0).const_mul (‖R.coeff j‖-‖R.residue‖)
  rw [setIntegral_congr_fun measurableSet_Ioi pt,integral_finsetSum _ (fun j _ => int j)] at h
  apply le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]; rw [mul_zero,exp_zero,neg_div_neg_eq,div_eq_mul_inv,one_div]; ring

end Series
end Littlewood.InverseLayer
