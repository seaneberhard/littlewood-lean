module

public import Littlewood.StoppingTree

@[expose] public section

/-! Proposition 2.13. Localizing the sharp Fourier half-line at a dilation
of a thick progression. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Pointwise Topology
namespace Littlewood

theorem projection_pairing {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar) (m : ℤ) :
    ⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ = ∫ x, ⟪lowerProjection f hf m x,g x⟫_ℂ ∂torusHaar := by
  have h := LinearIsometryEquiv.inner_map_map (fourierBasis (T := (1:ℝ))).repr (lowerProjection f hf m) (hg.toLp g)
  rw [show prefixSpectrum f hf m = fourierBasis.repr (lowerProjection f hf m) from (fourierBasis.repr.apply_symm_apply _).symm,
    fourierVector,h,L2.inner_def]
  apply integral_congr_ae; filter_upwards [hg.coeFn_toLp] with x hx
  exact congrArg (fun z => ⟪lowerProjection f hf m x,z⟫_ℂ) hx

private theorem far_pairing (Q : ThickProgression) {ε Γ L M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hsmall : torusHaar.real Q.carrier ≤ ε)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hfs : Function.support f ⊆ Q.carrier) (hfB : ∀ x, ‖f x‖ ≤ L)
    (hgs : Disjoint (Function.support g) (localizationDilation ε Γ • Q.carrier)) (hgB : ∀ x, ‖g x‖ ≤ M) :
    ‖⟪prefixSpectrum f hf 0,fourierVector g hg⟫_ℂ‖ ≤
      Real.sqrt (2*ε*L*arcMass f univ)*Real.sqrt (arcEnergy g univ)+(16*Real.pi/Γ*M)*arcMass f univ := by
  let u := lowerProjection g hg 0
  let A := 2*ε*L*arcMass f univ
  let B := Real.sqrt (arcEnergy g univ)
  let C := (16*Real.pi/Γ*M)*arcMass f univ
  have hu : arcEnergy u univ ≤ arcEnergy g univ := by simpa [arcEnergy,u] using lowerProjection_energy hg 0
  have each (δ : ℝ) (hδ : 0 < δ) :
      ‖⟪prefixSpectrum f hf 0,fourierVector g hg⟫_ℂ‖ ≤ Real.sqrt (A+L^2*δ)*B+C := by
    obtain ⟨U,hQU,hU,_,hextra⟩ := Q.compact_carrier.measurableSet.exists_isOpen_diff_lt (μ := torusHaar)
      (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨r,hr,hmesh⟩ := Q.compact_carrier.exists_thickening_subset_open hU hQU
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
    have hbase : torusHaar.real (Q.carrier ∩ circleCell 0 1) ≤ 2*ε*torusHaar.real (circleCell 0 1) := by
      rw [circleCell_univ,inter_univ,probReal_univ]; linarith
    have h := stopping_tree_estimate Q hε hε' hΓ hL hM hU hmesh hf hg hfs hfB hgs hgB n
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) < 1) le_rfl (by simpa using (div_lt_iff₀ hr).mp hn) hbase
    rw [circleCell_univ] at h
    rw [projection_duality hf hg]
    change ‖∫ x, ⟪f x,u x⟫_ℂ ∂torusHaar‖ ≤ _
    have he : arcPair f u univ = ∫ x, ⟪f x,u x⟫_ℂ ∂torusHaar := by simp [arcPair]
    rw [← he]; apply h.trans
    apply add_le_add_left; apply mul_le_mul _ (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    simpa [cellCost,A,Measure.real] using add_le_add_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_lt_of_lt_ofReal hextra).le (sq_nonneg L)) A
  have hc : Continuous (fun δ : ℝ => Real.sqrt (A+L^2*δ)*B+C) := by fun_prop
  have lim := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [mul_zero,add_zero] using ge_of_tendsto lim (Filter.mem_of_superset self_mem_nhdsWithin each)

private theorem zero_localization (Q : ThickProgression) {ε Γ L M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hsmall : torusHaar.real Q.carrier ≤ ε)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hfs : Function.support f ⊆ Q.carrier) (hfB : ∀ x, ‖f x‖ ≤ L) (hgB : ∀ x, ‖g x‖ ≤ M) :
    ‖⟪prefixSpectrum f hf 0,fourierVector g hg⟫_ℂ‖ ≤
      Real.sqrt (arcEnergy f univ)*Real.sqrt (arcEnergy g (localizationDilation ε Γ • Q.carrier)) +
      Real.sqrt (2*ε*L*arcMass f univ)*Real.sqrt (arcEnergy g univ)+(16*Real.pi/Γ*M)*arcMass f univ := by
  let D := localizationDilation ε Γ • Q.carrier
  have hm : MeasurableSet D := by
    dsimp [D,localizationDilation]; rw [ThickProgression.sumset_carrier_dilate]; exact (Q.dilate _).compact_carrier.measurableSet
  let v := lowerProjection f hf 0
  let g' := Dᶜ.indicator g
  have hg' : MemLp g' 2 torusHaar := hg.indicator hm.compl.nullMeasurableSet
  have hs : Disjoint (Function.support g') D := disjoint_compl_left.mono_left (support_indicator_subset ..)
  have hB (x : Torus) : ‖g' x‖ ≤ M := by by_cases hx : x ∈ D <;> simp [g',hx,hgB,hM]
  have H := far_pairing Q hε hε' hΓ hL hM hsmall hf hg' hfs hfB hs hB
  have hfar : arcEnergy g' univ ≤ arcEnergy g univ := by
    simp only [arcEnergy,setIntegral_univ]
    apply integral_mono (hg'.integrable_norm_pow (p := 2) (by decide)) (hg.integrable_norm_pow (p := 2) (by decide))
    intro x; by_cases hx : x ∈ D <;> simp [g',hx,sq_nonneg]
  have e : ⟪prefixSpectrum f hf 0,fourierVector g' hg'⟫_ℂ = arcPair v g Dᶜ := by
    rw [projection_pairing hf hg',arcPair,← integral_indicator hm.compl]
    apply integral_congr_ae; apply ae_of_all; intro x; by_cases hx : x ∈ D <;> simp [g',hx,v]
  rw [e] at H
  have hnear : arcEnergy v D ≤ arcEnergy f univ := by
    apply (setIntegral_le_integral ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))
      (ae_of_all _ fun x => sq_nonneg _)).trans
    simpa [v,arcEnergy] using lowerProjection_energy hf 0
  have hn := (pairing_Cauchy ((Lp.memLp v).restrict D) (hg.restrict D)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnear) (Real.sqrt_nonneg _))
  have he := integral_add_compl hm (pair_integrable (Lp.memLp v) hg)
  rw [projection_pairing hf hg,← he]
  have ht := norm_add_le (arcPair v g D) (arcPair v g Dᶜ)
  have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfar) (Real.sqrt_nonneg (2*ε*L*arcMass f univ))
  change ‖arcPair v g D+arcPair v g Dᶜ‖ ≤ _
  change ‖arcPair v g D‖ ≤ Real.sqrt (arcEnergy f univ)*Real.sqrt (arcEnergy g D) at hn
  linarith only [ht,H,hn,hle]

/-- Proposition 2.13 with absolute constant 16π; it also holds for Γ ≥ 2 and ε = 1/2. -/
theorem half_line_localization (Q : ThickProgression) {ε Γ L M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hsmall : torusHaar.real Q.carrier ≤ ε)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hfs : Function.support f ⊆ Q.carrier) (hfB : ∀ x, ‖f x‖ ≤ L) (hgB : ∀ x, ‖g x‖ ≤ M) (m : ℤ) :
    ‖⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ‖ ≤
      Real.sqrt (arcEnergy f univ)*Real.sqrt (arcEnergy g (localizationDilation ε Γ • Q.carrier)) +
      Real.sqrt (2*ε*L*arcMass f univ)*Real.sqrt (arcEnergy g univ)+(16*Real.pi/Γ*M)*arcMass f univ := by
  let T (F : Torus → ℂ) (x : Torus) := fourier (-m) x*F x
  have ht (F : Torus → ℂ) (x : Torus) : ‖T F x‖ = ‖F x‖ := by simp only [T,norm_mul,norm_character,one_mul]
  have hTf := memLp_modulate hf (-m)
  have hTg := memLp_modulate hg (-m)
  have hS : Function.support (T f) ⊆ Q.carrier := fun x hx => hfs (right_ne_zero_of_mul hx)
  have H := zero_localization Q hε hε' hΓ hL hM hsmall hTf hTg hS (fun x => (ht f x).le.trans (hfB x)) (fun x => (ht g x).le.trans (hgB x))
  change ‖⟪prefixSpectrum (T f) hTf 0,fourierVector (T g) hTg⟫_ℂ‖ ≤ _ at H
  have he : ⟪prefixSpectrum (T f) hTf 0,fourierVector (T g) hTg⟫_ℂ = ⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← (Equiv.addRight m).tsum_eq (fun n => ⟪prefixSpectrum f hf m n,fourierVector g hg n⟫_ℂ)]
    apply tsum_congr; intro n
    change ⟪if n ≤ 0 then fourierCoeff (T f) n else 0,fourierVector (T g) hTg n⟫_ℂ =
      ⟪if n+m ≤ m then fourierCoeff f (n+m) else 0,fourierVector g hg (n+m)⟫_ℂ
    simp only [T,fourierVector_apply,coeff_modulate,sub_neg_eq_add,add_le_iff_nonpos_left]
  rw [he] at H
  simpa only [arcMass,arcEnergy,norm_mul,norm_character,one_mul] using H

end Littlewood
