module

public import Littlewood.SimpleRaySeries

@[expose] public section

/-! Uniform positivity of the energy for every noninterval diagram with
simple rays, the second assertion of Lemma 4.11. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate Classical
namespace Littlewood.Diagrams.SimpleRay

/-- Reflection in the two variables, followed by a unit character, puts an
extra row strictly to the left of the pole's series. -/
theorem orient (X : Finset (ℤ×ℤ)) (ne : X.Nonempty) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1) :
    ∃ Y : Finset (ℤ×ℤ), (∃ p ∈ Y,p.1 < 0) ∧ (∀ p ∈ Y,p.2 ≠ 0 ∧ p.2 ≠ 1) ∧
      ∀ z v : Torus,1-fourier 1 z ≠ 0 → ‖model z v+extraSum Y z v‖=‖model z v+extraSum X z v‖ := by
  by_cases neg : ∃ p ∈ X,p.1 < 0
  · exact ⟨X,neg,off,fun _ _ _ => rfl⟩
  let mirror (p : ℤ×ℤ) : ℤ×ℤ := (-1-p.1,1-p.2)
  have inj : Function.Injective mirror := by
    intro p q eq; have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    dsimp only [mirror] at a b; exact Prod.ext (by omega) (by omega)
  obtain ⟨p,hp⟩ := ne
  have pn : 0 ≤ p.1 := le_of_not_gt (fun e => neg ⟨p,hp,e⟩)
  refine ⟨X.image mirror,⟨mirror p,mem_image_of_mem _ hp,by dsimp [mirror]; omega⟩,?_,?_⟩
  · intro q hq; obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨a,b⟩ := off _ hr; dsimp only [mirror]; constructor <;> omega
  intro z v hz
  let u := fourier (-1) z*fourier 1 v
  have unit : ‖u‖=1 := by simp only [u,norm_mul,norm_character,mul_one]
  have inv (x : Torus) : fourier (-1) x*fourier 1 x=1 := by rw [← fourier_add]; simp
  have model_eq : model z v=u*conj (model z v) := by
    have nz : 1-fourier (-1) z ≠ 0 := by
      rw [show fourier (-1) z=conj (fourier 1 z) from fourier_neg,← map_one (starRingEnd ℂ),← map_sub]; exact fun e => hz ((starRingEnd ℂ).injective (e.trans (map_zero _).symm))
    simp only [model,u,map_div₀,map_sub,map_one,← fourier_neg]
    field_simp [hz,nz]
    linear_combination (fourier 1 v-1)*inv z + (fourier (-1) z*(1-fourier 1 z))*inv v
  have sum_eq : extraSum (X.image mirror) z v=u*conj (extraSum X z v) := by
    unfold extraSum; rw [sum_image inj.injOn,map_sum,mul_sum]
    apply sum_congr rfl; intro r _
    simp only [mirror,sub_eq_add_neg,fourier_add,map_mul,← fourier_neg,u]; ring
  rw [sum_eq,model_eq,← mul_add,← map_add,norm_mul,unit,one_mul,Complex.norm_conj]
  rw [← model_eq]

theorem weight_bounds (v : Torus) : 0 ≤ rowWeight v ∧ rowWeight v ≤ 1 := by
  have b := norm_sub_le (1:ℂ) (fourier 1 v); rw [norm_one,norm_character] at b
  unfold rowWeight chord; constructor <;> linarith only [b,norm_nonneg (1-fourier 1 v)]

theorem extra_cont (X : Finset (ℤ×ℤ)) :
    Continuous (fun p : Torus×Torus => extraSum X p.1 p.2) :=
  continuous_finsetSum _ fun q _ => ((fourier q.1).continuous.comp continuous_fst).mul ((fourier q.2).continuous.comp continuous_snd)

theorem extra_bound (X : Finset (ℤ×ℤ)) (z v : Torus) : ‖extraSum X z v‖ ≤ X.card := by
  unfold extraSum; exact (norm_sum_le ..).trans_eq (by simp)

theorem model_meas : Measurable (fun p : Torus×Torus => model p.1 p.2) :=
  (measurable_const.sub ((fourier 1).continuous.measurable.comp measurable_snd)).div
    (measurable_const.sub ((fourier 1).continuous.measurable.comp measurable_fst))

theorem weight_cont : Continuous rowWeight := continuous_const.sub ((continuous_const.sub (fourier 1).continuous).norm.div_const 2)

theorem weighted_integrable (X : Finset (ℤ×ℤ)) :
    Integrable (fun p : Torus×Torus => rowWeight p.2*excess X p.1 p.2) (torusHaar.prod torusHaar) := by
  have h : Measurable (fun p : Torus×Torus => excess X p.1 p.2) := (model_meas.add (extra_cont X).measurable).norm.sub model_meas.norm
  apply (integrable_const (X.card:ℝ)).mono' ((weight_cont.measurable.comp measurable_snd).mul h).aestronglyMeasurable
  apply ae_of_all; intro p; change ‖rowWeight p.2*excess X p.1 p.2‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (weight_bounds _).1]
  apply (mul_le_mul_of_nonneg_right (weight_bounds _).2 (norm_nonneg _)).trans
  rw [one_mul,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_left]; exact extra_bound X _ _)

theorem weighted_energy (X : Finset (ℤ×ℤ)) (neg : ∃ p ∈ X,p.1 < 0) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1) :
    2*(2-6/π) ≤ π*(∫ z : Torus,∫ v : Torus,rowWeight v*excess X z v ∂torusHaar ∂torusHaar) := by
  let d (j : ℕ) (v : Torus) := rowWeight v*(‖coefficient X j v‖-chord v)/((j:ℝ)+1/2)
  have di (j : ℕ) : Integrable (d j) torusHaar :=
    ((weight_cont.mul ((coefficient_continuous X j).norm.sub (continuous_const.sub (fourier 1).continuous).norm)).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fibre : ∀ᵐ v ∂torusHaar, (∑ j ∈ range (rowCount X),d j v) ≤ π*(∫ z,rowWeight v*excess X z v ∂torusHaar) := by
    filter_upwards [nonzero_character_ae] with v hv
    let R := series X v hv
    have bound := mul_le_mul_of_nonneg_left R.weighted_coefficients_le_excess (weight_bounds v).1
    have e : (fun z => ‖R.value z‖-‖InverseLayer.pole R.residue z‖)=ᵐ[torusHaar] (fun z => excess X z v) := by
      filter_upwards [nonzero_character_ae] with z hz
      dsimp only [excess]; rw [series_norm X z v hz hv]; rfl
    rw [integral_congr_ae e,mul_sum] at bound
    rw [integral_const_mul]
    calc
      _ = ∑ j ∈ range R.cutoff,rowWeight v*((‖R.coeff j‖-‖R.residue‖)/((j:ℝ)+1/2)) := by
        apply sum_congr rfl; intro j _; dsimp only [d,R,series,chord]; ring
      _ ≤ _ := bound
      _ = _ := by ring
  have wi := weighted_integrable X
  have cmp := integral_mono_ae (integrable_finsetSum _ (fun j _ => di j)) (wi.integral_prod_right.const_mul π) fibre
  rw [integral_finsetSum _ (fun j _ => di j),integral_const_mul] at cmp
  rw [integral_integral_swap (f := fun z v => rowWeight v*excess X z v) wi]
  apply le_trans _ cmp
  obtain ⟨p,hp,pn⟩ := neg
  obtain ⟨nr,first⟩ := leading_negative X hp pn
  have positive : 0 ≤ 2-6/π := sub_nonneg.mpr ((div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_three]))
  have mean (j) : (∫ v,d j v ∂torusHaar)=(∫ v,rowWeight v*(‖coefficient X j v‖-chord v) ∂torusHaar)/((j:ℝ)+1/2) := integral_div ..
  have nn (j : ℕ) (hj : j ∈ range (rowCount X)) : 0 ≤ ∫ v,d j v ∂torusHaar := by
    rw [mean]; apply div_nonneg _ (by positivity)
    apply le_trans _ (coefficient_gains X off (mem_range.mp hj)); split_ifs <;> positivity
  apply le_trans _ (single_le_sum nn (mem_range.mpr nr))
  rw [mean]; have lead := coefficient_gains X off (j := 0) nr
  rw [ite_eq_left first] at lead; norm_num; linarith only [lead]

end Littlewood.Diagrams.SimpleRay

namespace Littlewood.Diagrams

/-- The energy assertion of Lemma 4.11, with the explicit gain from (4.4). -/
theorem Diagram.simple_ray_energy_gap (G : Diagram) (sr : G.SimpleRays) (ni : ¬G.IsInterval) :
    2*(2-6/π) ≤ π*G.energy := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sr
  let X := G.extra.image (fun p => (p.1+(a-b)*p.2-a,p.2))
  have off (p) (hp : p∈X) : p.2 ≠ 0 ∧ p.2 ≠ 1 := by obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact G.off_rays q hq
  have ne : X.Nonempty := (nonempty_iff_ne_empty.mpr (fun e => ni ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,e⟩)).image _
  obtain ⟨Y,neg,good,reflection⟩ := SimpleRay.orient X ne off
  have weighted := SimpleRay.weighted_energy Y neg good
  have eq : (fun z => ∫ v : Torus,rowWeight v*SimpleRay.excess Y z v ∂torusHaar)=ᵐ[torusHaar]
      (fun z => ∫ v : Torus,rowWeight v*SimpleRay.excess X z v ∂torusHaar) := by
    filter_upwards [nonzero_character_ae] with z hz
    exact integral_congr_ae (.of_forall fun v => by dsimp only [SimpleRay.excess]; rw [reflection z v hz])
  rw [integral_congr_ae eq] at weighted
  exact weighted.trans (mul_le_mul_of_nonneg_left (G.simple_ray_energy ha hb).2 pi_pos.le)

end Littlewood.Diagrams
