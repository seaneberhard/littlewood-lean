module

public import Littlewood.SimpleRayTailModel
public import Littlewood.SimpleRayPoleCosts

@[expose] public section

/-! The two terms in the simple-ray tail. The coefficient part uses the
inverse layer. The chord part uses a supporting line of the convex high-scale
kernel on each horizontal fibre. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace Littlewood.Diagrams.SimpleRay
open InverseLayer Set

private theorem regular {f : Torus → ℝ} (c : Continuous f) : Integrable f torusHaar :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem chordWeight_cont : Continuous chordWeight := chord_cont.div_const 2

theorem chordWeight_norm (v : Torus) : ‖chordWeight v‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ chordWeight v from div_nonneg (norm_nonneg _) (by norm_num))]
  change chord v/2 ≤ 1; linarith only [chord_le_two v]

theorem chordWeight_mean : (∫ v,chordWeight v ∂torusHaar)=2/π := by
  unfold chordWeight; rw [integral_div,chord_mean]; ring

theorem rowWeight_mean : (∫ v,rowWeight v ∂torusHaar)=1-2/π := by
  change (∫ v,1-chordWeight v ∂torusHaar)=_
  rw [integral_sub (f := fun _ => (1:ℝ)) (g := chordWeight) (integrable_const _) (regular chordWeight_cont),integral_const,probReal_univ,one_smul,chordWeight_mean]

theorem cost_parts :
    Integrable (fun v => rowWeight v*poleCost (chord v)) torusHaar ∧
    Integrable (fun v => chordWeight v*poleCost (chord v)) torusHaar ∧
    (∫ v,poleCost (chord v) ∂torusHaar)=(∫ v,rowWeight v*poleCost (chord v) ∂torusHaar)+
      ∫ v,chordWeight v*poleCost (chord v) ∂torusHaar := by
  have wi := cost_profile.1.bdd_mul (c := 1) weight_cont.aestronglyMeasurable
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_bounds v).1]; exact (weight_bounds v).2)
  have ci := cost_profile.1.bdd_mul (c := 1) chordWeight_cont.aestronglyMeasurable (.of_forall chordWeight_norm)
  refine ⟨wi,ci,?_⟩
  rw [← integral_add (f := fun v => rowWeight v*poleCost (chord v)) (g := fun v => chordWeight v*poleCost (chord v)) wi ci]
  exact integral_congr_ae (.of_forall fun v => by dsimp only [rowWeight,chordWeight]; ring)

private theorem fibre_tail (X : Finset (ℤ×ℤ)) (v : Torus) (hv : 1-fourier 1 v ≠ 0) :
    let R := series X v hv
    (∫ z,highExcess X z v ∂torusHaar)=∫ t in Ioi (1:ℝ),R.layer t-poleLayer (chord v) t := by
  intro R
  have pm : Measurable (pole R.residue) := measurable_const.div (measurable_const.sub (fourier 1).continuous.measurable)
  have e : (fun z => highExcess X z v)=ᵐ[torusHaar] (fun z => highKernel ‖R.value z‖-highKernel ‖pole R.residue z‖) := by
    filter_upwards [nonzero_character_ae] with z hz
    dsimp only [highExcess,amplitude]; rw [series_norm X z v hz hv]; rfl
  rw [integral_congr_ae e,(relative_high R.value_measurable pm R.norm_difference_integrable).2]
  apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
  have tp : 0 < t := zero_lt_one.trans ht
  change (∫ z,kernel ‖R.value z‖ t-kernel ‖pole R.residue z‖ t ∂torusHaar)=_
  rw [integral_sub (R.layer_formula tp).1 (pole_layer R.residue tp).1,(pole_layer R.residue tp).2]; rfl

theorem row_tail (X : Finset (ℤ×ℤ)) (neg : ∃ p ∈ X,p.1 < 0) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1)
    {r : ℝ} (rp : 0 < r) (rl : r < 1) :
    2*(1-r)*(2-6/π)+(∫ v,rowWeight v*poleCost (chord v) ∂torusHaar)-
      cutTime r*(1-2/π)-cutSlope r*(4/π-1) ≤
        ∫ v : Torus,∫ z : Torus,rowWeight v*highExcess X z v ∂torusHaar ∂torusHaar := by
  let d (j : ℕ) (v : Torus) := rowFactor (cutTime r) j*(rowWeight v*(‖coefficient X j v‖-chord v))
  have di (j : ℕ) : Integrable (d j) torusHaar :=
    regular (continuous_const.mul (weight_cont.mul ((coefficient_continuous X j).norm.sub chord_cont)))
  let T (v : Torus) := (∑ j ∈ range (rowCount X),d j v)+rowWeight v*poleCost (chord v)-
      cutTime r*rowWeight v-cutSlope r*(rowWeight v*chord v)
  have si := integrable_finsetSum (range (rowCount X)) (fun j _ => di j)
  have cI := (regular weight_cont).const_mul (cutTime r)
  have wI := (regular (weight_cont.mul chord_cont)).const_mul (cutSlope r)
  have ti : Integrable T torusHaar := (((si.add cost_parts.1).sub cI).sub wI)
  have cmp : (∫ v,T v ∂torusHaar) ≤ ∫ v : Torus,∫ z : Torus,rowWeight v*highExcess X z v ∂torusHaar ∂torusHaar := by
    apply integral_mono_ae ti (weighted_parts X).1.integral_prod_right
    filter_upwards [nonzero_character_ae] with v hv
    let R := series X v hv
    have bound := mul_le_mul_of_nonneg_left (R.tail_lower rp rl) (weight_bounds v).1
    change T v ≤ ∫ z : Torus,rowWeight v*highExcess X z v ∂torusHaar
    rw [integral_const_mul,fibre_tail X v hv]
    have e : T v=rowWeight v*((∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*rowFactor (cutTime r) j)+
        poleCost ‖R.residue‖-cutTime r-‖R.residue‖*cutSlope r) := by
      have sums : (∑ j ∈ range (rowCount X),d j v)=rowWeight v*(∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*rowFactor (cutTime r) j) := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; dsimp only [d,R,series,chord]; ring
      dsimp only [T]; rw [sums]; change _=rowWeight v*((∑ j ∈ range R.cutoff,(‖R.coeff j‖-‖R.residue‖)*rowFactor (cutTime r) j)+poleCost (chord v)-cutTime r-chord v*cutSlope r); ring
    exact e.le.trans bound
  have mean : (∫ v,T v ∂torusHaar)=(∑ j ∈ range (rowCount X), ∫ v,d j v ∂torusHaar)+
      (∫ v,rowWeight v*poleCost (chord v) ∂torusHaar)-cutTime r*(1-2/π)-cutSlope r*(4/π-1) := by
    unfold T
    rw [integral_sub (f := fun v => (∑ j ∈ range (rowCount X),d j v)+rowWeight v*poleCost (chord v)-cutTime r*rowWeight v) (g := fun v => cutSlope r*(rowWeight v*chord v)) ((si.add cost_parts.1).sub cI) wI,
      integral_sub (f := fun v => (∑ j ∈ range (rowCount X),d j v)+rowWeight v*poleCost (chord v)) (g := fun v => cutTime r*rowWeight v) (si.add cost_parts.1) cI,
      integral_add (f := fun v => ∑ j ∈ range (rowCount X),d j v) (g := fun v => rowWeight v*poleCost (chord v)) si cost_parts.1,
      integral_finsetSum _ (fun j _ => di j),integral_const_mul,integral_const_mul,rowWeight_mean,weight_chord_mean]
  obtain ⟨p,hp,pn⟩ := neg; obtain ⟨nr,first⟩ := leading_negative X hp pn
  have positive : 0 ≤ 2-6/π := sub_nonneg.mpr ((div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_three]))
  have nn (j : ℕ) (hj : j ∈ range (rowCount X)) : 0 ≤ ∫ v,d j v ∂torusHaar := by
    unfold d; rw [integral_const_mul]; apply mul_nonneg (rowFactor_nonneg ..)
    apply le_trans _ (coefficient_gains X off (mem_range.mp hj)); split_ifs <;> positivity
  have gain := single_le_sum nn (mem_range.mpr nr)
  have lead := coefficient_gains X off (j := 0) nr; rw [ite_eq_left first] at lead
  have l := mul_le_mul_of_nonneg_left lead (rowFactor_nonneg (cutTime r) 0)
  change (∫ v,d 0 v ∂torusHaar) ≤ _ at gain
  unfold d at gain; rw [integral_const_mul] at gain; rw [rowFactor_first rp rl] at l gain
  rw [mean] at cmp; linarith only [l,gain,cmp]

private theorem chord_fibre (X : Finset (ℤ×ℤ)) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1) (z : Torus) :
    (∫ v,chordWeight v*lowKernel (chord v/chord z) ∂torusHaar)-
      (2/π)*lowKernel ((π/2)/chord z) ≤ ∫ v,chordWeight v*highExcess X z v ∂torusHaar := by
  let s := (π/2)/chord z
  let A (v : Torus) := ‖amplitude X z v‖
  let B (v : Torus) := chord v/chord z
  have bc : Continuous B := chord_cont.div_const _
  have ac : Continuous A := (((continuous_const.sub (fourier 1).continuous).div_const _).add
    ((extra_cont X).comp (continuous_const.prodMk continuous_id))).norm
  have iA := regular (chordWeight_cont.mul ac)
  have iB := regular (chordWeight_cont.mul bc)
  have baseline : (∫ v,chordWeight v*B v ∂torusHaar)=(2/π)*s := by
    have e (v : Torus) : chordWeight v*B v=chord v^2/(2*chord z) := by dsimp only [chordWeight,B]; ring
    simp_rw [e]; rw [integral_div,chord_square_mean]; dsimp only [s]; field_simp [pi_ne_zero]
  have amplitudeMean : (2/π)*s ≤ ∫ v,chordWeight v*A v ∂torusHaar := by
    have h := chord_weighted_excess X off z
    have e (v : Torus) : chord v/2*excess X z v=chordWeight v*A v-chordWeight v*B v := by rw [← mul_sub]; dsimp only [chordWeight,A,B,amplitude,excess]; rw [norm_model]
    simp_rw [e] at h; rw [integral_sub (f := fun v => chordWeight v*A v) (g := fun v => chordWeight v*B v) iA iB,baseline] at h; linarith only [h]
  let q := 2*arctan s
  have qp : 0 ≤ q := mul_nonneg (by norm_num) (arctan_nonneg.mpr (div_nonneg (by positivity) (norm_nonneg _)))
  have ci := regular chordWeight_cont
  have hiA := regular (chordWeight_cont.mul (high_cont.comp ac))
  have hiB := regular (chordWeight_cont.mul (high_cont.comp bc))
  have liB := regular (chordWeight_cont.mul (low_cont.comp bc))
  have point (v : Torus) : highKernel s*chordWeight v+q*(chordWeight v*A v)-q*s*chordWeight v ≤ chordWeight v*highKernel (A v) := by
    have h := mul_le_mul_of_nonneg_left (high_tangent s (A v)) (show 0 ≤ chordWeight v from div_nonneg (norm_nonneg _) (by norm_num))
    dsimp only [q]; linarith only [h]
  have tangent := integral_mono (((ci.const_mul (highKernel s)).add (iA.const_mul q)).sub (ci.const_mul (q*s))) hiA point
  change (∫ v,highKernel s*chordWeight v+q*(chordWeight v*A v)-q*s*chordWeight v ∂torusHaar) ≤ _ at tangent
  rw [integral_sub (f := fun v => highKernel s*chordWeight v+q*(chordWeight v*A v)) (g := fun v => q*s*chordWeight v)
    ((ci.const_mul _).add (iA.const_mul _)) (ci.const_mul _),integral_add (f := fun v => highKernel s*chordWeight v) (g := fun v => q*(chordWeight v*A v)) (ci.const_mul _) (iA.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,chordWeight_mean] at tangent
  have e (v : Torus) : chordWeight v*highExcess X z v=chordWeight v*highKernel (A v)-chordWeight v*highKernel (B v) := by
    dsimp only [highExcess,A,B]; rw [norm_model]; ring
  have lin (v : Torus) : chordWeight v*highKernel (B v)=π*(chordWeight v*B v)-chordWeight v*lowKernel (B v) := by unfold lowKernel; ring
  simp_rw [e]; rw [integral_sub (f := fun v => chordWeight v*highKernel (A v)) (g := fun v => chordWeight v*highKernel (B v)) hiA hiB]; simp_rw [lin]
  rw [integral_sub (f := fun v => π*(chordWeight v*B v)) (g := fun v => chordWeight v*lowKernel (B v)) (iB.const_mul _) liB,integral_const_mul,baseline]
  change _-(2/π)*lowKernel s ≤ _
  change _ ≤ (∫ v,chordWeight v*highKernel (A v) ∂torusHaar)-(π*((2/π)*s)-(∫ v,chordWeight v*lowKernel (B v) ∂torusHaar))
  change (∫ v,chordWeight v*lowKernel (B v) ∂torusHaar)-(2/π)*(π*s-highKernel s) ≤ _
  change _ ≤ (∫ v,chordWeight v*highKernel (A v) ∂torusHaar) at tangent
  linarith only [tangent,mul_le_mul_of_nonneg_left amplitudeMean qp]

theorem chord_tail (X : Finset (ℤ×ℤ)) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1) :
    (∫ v,chordWeight v*poleCost (chord v) ∂torusHaar)-(2/π)*poleCost (π/2) ≤
      ∫ z : Torus,∫ v : Torus,chordWeight v*highExcess X z v ∂torusHaar ∂torusHaar := by
  let W (z v : Torus) := chordWeight v*lowKernel (chord v/chord z)
  have wi : Integrable (fun p : Torus×Torus => W p.1 p.2) (torusHaar.prod torusHaar) :=
    joint_low_integrable.bdd_mul (c := 1) (chordWeight_cont.comp continuous_snd).aestronglyMeasurable (.of_forall fun p => chordWeight_norm p.2)
  have mean : (∫ z : Torus,∫ v : Torus,W z v ∂torusHaar ∂torusHaar)=∫ v,chordWeight v*poleCost (chord v) ∂torusHaar := by
    rw [integral_integral_swap (f := W) wi]
    apply integral_congr_ae; apply ae_of_all; intro v
    dsimp only [W]; rw [integral_const_mul,(mean_low_pole (b := chord v) (norm_nonneg _)).2]
  have s := mean_low_pole (b := π/2) (by positivity)
  have cmp := integral_mono (wi.integral_prod_left.sub (s.1.const_mul (2/π))) (weighted_parts X).2.1.integral_prod_left (chord_fibre X off)
  change (∫ z,(∫ v,W z v ∂torusHaar)-(2/π)*lowKernel ((π/2)/chord z) ∂torusHaar) ≤ _ at cmp
  rw [integral_sub (f := fun z => ∫ v,W z v ∂torusHaar) (g := fun z => (2/π)*lowKernel ((π/2)/chord z)) wi.integral_prod_left (s.1.const_mul _),
    integral_const_mul,s.2,mean] at cmp; exact cmp

end Littlewood.Diagrams.SimpleRay
