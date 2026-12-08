module

public import Littlewood.ProgressionGrowth
public import Littlewood.ShiftKernel

@[expose] public section

/-! Proposition 2.11 with an actual probability measure on ℤ. The witness V
is retained for the mean-square estimates in Lemma 3.12. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood

theorem overlapSet_lower {Q : ThickProgression} {V : Set Torus} (hV : MeasurableSet V) {ε : ℝ}
    (hvol : torusHaar.real (V+Q.carrier) ≤ (1+ε)*torusHaar.real V) {θ : Torus} (hθ : θ ∈ Q.carrier) :
    (1-ε)*torusHaar.real V ≤ torusHaar.real (overlapSet V θ) := by
  let W := (fun x : Torus => x+θ) ⁻¹' V
  have hW : MeasurableSet W := hV.preimage (measurable_id.add measurable_const)
  have hWv : torusHaar.real W = torusHaar.real V :=
    (measurePreserving_add_right torusHaar θ).measureReal_preimage hV.nullMeasurableSet
  have hs : V ∪ W ⊆ V+Q.carrier := by
    intro x hx; rcases hx with h | h
    · exact ⟨x,h,0,Q.zero_carrier,add_zero _⟩
    · exact ⟨x+θ,h,-θ,ThickProgression.neg_mem hθ,by simp⟩
  have h := measureReal_union_add_inter (μ := torusHaar) (s := V) hW
  rw [hWv] at h
  change _ ≤ torusHaar.real (V ∩ W)
  linarith only [h,(measureReal_mono hs).trans hvol]

theorem overlapSet_zero_off {V : Set Torus} {θ : Torus} (h : θ ∉ V-V) :
    torusHaar.real (overlapSet V θ) = 0 := by
  have he : overlapSet V θ = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro y ⟨hy,hyθ⟩
    exact h ⟨y+θ,hyθ,y,hy,by simp⟩
  simp [he]

theorem shift_factor_expectation (p : PMF ℤ) (θ : Torus) :
    (∫ h, ‖1-fourier h θ‖^2 ∂p.toMeasure) = 2*(1-(shiftTransform p θ).re) := by
  have hi : Integrable (fun n : ℤ => fourier n θ) p.toMeasure :=
    (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun n => (norm_character n θ).le)).integrable le_rfl
  have hp (h : ℤ) : ‖1-fourier h θ‖^2 = 2*(1-(fourier h θ).re) := by
    let z := fourier h θ
    have hz : Complex.normSq z = 1 := by rw [← Complex.sq_norm,norm_character]; norm_num
    change ‖1-z‖^2 = 2*(1-z.re)
    rw [Complex.normSq_apply] at hz
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    nlinarith
  simp_rw [hp]
  change (∫ x, 2*((fun _ : ℤ => (1:ℝ)) x - RCLike.re ((fun n : ℤ => fourier n θ) x)) ∂p.toMeasure) = _
  rw [integral_const_mul,integral_sub (integrable_const _) hi.re,integral_const,probReal_univ,one_smul,
    shiftTransform,integral_re hi]; rfl

/-- The bounded-rank law is always the squared Fourier spectrum of a single
dilate. The same integer j works for every progression of rank at most k. -/
theorem progression_shift_law (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∀ Q : ThickProgression, Q.steps.length ≤ k →
      ∃ (n : ℕ) (p : PMF ℤ), 0 < n ∧ 2*n ≤ j ∧
        (∀ h : ℤ, (p h).toReal = waveWeight (n • Q.carrier) h) ∧
        (∀ h : ℤ, p.toMeasure.real {h} ≤ (j:ℝ)^(k+1)*torusHaar.real Q.carrier) ∧
        (∀ θ : Torus, (shiftTransform p θ).im = 0 ∧ (shiftTransform p θ).re ∈ Icc (0:ℝ) 1 ∧
          shiftTransform p (-θ) = shiftTransform p θ) ∧
        (∀ θ ∈ Q.carrier, 1-ε ≤ (shiftTransform p θ).re) ∧
        (∀ θ ∉ j • Q.carrier, shiftTransform p θ = 0) ∧
        (∀ θ ∈ Q.carrier, (∫ h, ‖1-fourier h θ‖^2 ∂p.toMeasure) ≤ 2*ε) := by
  obtain ⟨N,hN,h⟩ := ThickProgression.small_growth_scale k hε
  refine ⟨2*N,by omega,?_⟩
  intro Q hQ
  obtain ⟨n,hn,hnN,hgrowth⟩ := h Q hQ
  let V := n • Q.carrier
  have he : V = (Q.dilate (n-1)).carrier := by
    rw [← ThickProgression.sumset_carrier_dilate,show n-1+1=n by omega]
  have hV : MeasurableSet V := he ▸ (Q.dilate (n-1)).compact_carrier.measurableSet
  have hv : 0 < torusHaar.real V := he ▸ (Q.dilate (n-1)).volume_pos
  let p := waveLaw V hV hv
  have ht (θ : Torus) := shiftTransform_waveLaw hV hv θ
  have hmass (h : ℤ) : (p h).toReal = waveWeight V h := ENNReal.toReal_ofReal (waveWeight_nonneg V h)
  have hon (θ : Torus) (hθ : θ ∈ Q.carrier) : 1-ε ≤ (shiftTransform p θ).re := by
    rw [ht,Complex.ofReal_re]
    apply (le_div_iff₀ hv).mpr
    exact overlapSet_lower hV (by simpa only [V,succ_nsmul] using hgrowth) hθ
  refine ⟨n,p,hn,by omega,hmass,?_,?_,hon,?_,?_⟩
  · intro h
    rw [Measure.real,p.toMeasure_apply_singleton h (measurableSet_singleton _),hmass]
    apply (waveWeight_le hV hv h).trans ((Q.sumset_volume hn).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
    calc
      (n:ℝ)^(Q.steps.length+1) ≤ (n:ℝ)^(k+1) := pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n ≤ 2*N by omega)) _
  · intro θ
    rw [ht,ht,overlapSet_even hV]
    exact ⟨Complex.ofReal_im _,⟨div_nonneg measureReal_nonneg hv.le,(div_le_one hv).mpr
      (measureReal_mono (fun _ hx => hx.1 : overlapSet V θ ⊆ V))⟩,rfl⟩
  · intro θ hθ
    have hs : V-V ⊆ (2*N) • Q.carrier := by
      rw [he,ThickProgression.sub_carriers,← he]
      change n • Q.carrier + n • Q.carrier ⊆ _
      rw [← add_nsmul]; exact Q.sumset_mono (by omega)
    rw [ht,overlapSet_zero_off (fun hx => hθ (hs hx)),zero_div,Complex.ofReal_zero]
  · intro θ hθ; rw [shift_factor_expectation]; linarith only [hon θ hθ]

end Littlewood
