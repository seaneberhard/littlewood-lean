module

public import Littlewood.HalfLineLocalization

@[expose] public section

/-! Proposition 2.13 for equivalence classes of essentially bounded functions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Pointwise ENNReal
namespace Littlewood

theorem half_line_localization_ae (Q : ThickProgression) {ε Γ L M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hsmall : torusHaar.real Q.carrier ≤ ε)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hfs : ∀ᵐ x ∂torusHaar, x ∉ Q.carrier → f x = 0)
    (hfB : ∀ᵐ x ∂torusHaar, ‖f x‖ ≤ L) (hgB : ∀ᵐ x ∂torusHaar, ‖g x‖ ≤ M) (m : ℤ) :
    ‖⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ‖ ≤
      Real.sqrt (arcEnergy f univ)*Real.sqrt (arcEnergy g (localizationDilation ε Γ • Q.carrier)) +
      Real.sqrt (2*ε*L*arcMass f univ)*Real.sqrt (arcEnergy g univ)+(16*Real.pi/Γ*M)*arcMass f univ := by
  classical
  let F (x : Torus) := if x ∈ Q.carrier ∧ ‖f x‖ ≤ L then f x else 0
  let G (x : Torus) := if ‖g x‖ ≤ M then g x else 0
  have ef : f =ᵐ[torusHaar] F := by
    filter_upwards [hfs,hfB] with x hs hb
    by_cases hx : x ∈ Q.carrier
    · simp [F,hx,hb]
    · simp [F,hx,hs hx]
  have eg : g =ᵐ[torusHaar] G := by filter_upwards [hgB] with x hx; simp [G,hx]
  have hF := hf.ae_eq ef
  have hG := hg.ae_eq eg
  have hs : Function.support F ⊆ Q.carrier := by intro x hx; by_contra hn; exact hx (by simp [F,hn])
  have hfb (x : Torus) : ‖F x‖ ≤ L := by dsimp only [F]; split <;> simp_all
  have hgb (x : Torus) : ‖G x‖ ≤ M := by dsimp only [G]; split <;> simp_all
  have hpre : prefixSpectrum F hF m = prefixSpectrum f hf m := by
    ext n; change (if n ≤ m then fourierCoeff F n else 0) = if n ≤ m then fourierCoeff f n else 0
    rw [coeff_ae ef.symm]
  have hv : fourierVector G hG = fourierVector g hg := by ext n; simp only [fourierVector_apply,coeff_ae eg]
  have mass : arcMass F univ = arcMass f univ := integral_congr_ae (ef.symm.filter_mono ae_restrict_le |>.fun_comp norm)
  have energy {v w : Torus → ℂ} (h : v =ᵐ[torusHaar] w) (S : Set Torus) : arcEnergy v S = arcEnergy w S :=
    integral_congr_ae ((h.filter_mono ae_restrict_le).fun_comp (fun z => ‖z‖^2))
  simpa only [hpre,hv,mass,energy ef.symm,energy eg.symm] using
    half_line_localization Q hε hε' hΓ hL hM hsmall hF hG hs hfb hgb m

private theorem linfty_bound (f : Lp ℂ ∞ torusHaar) : ∀ᵐ x ∂torusHaar, ‖f x‖ ≤ ‖f‖ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup (⇑f) torusHaar] with x hx
  have he := ENNReal.toReal_mono (by simpa only [← eLpNorm_exponent_top (Lp.memLp f).aestronglyMeasurable] using Lp.eLpNorm_ne_top f) hx
  simpa [Lp.norm_def,eLpNorm_exponent_top (Lp.memLp f).aestronglyMeasurable] using he

/-- The test norms in this version are the essential supremum norms in L∞. -/
theorem linfty_half_line_localization (Q : ThickProgression) {ε Γ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hsmall : torusHaar.real Q.carrier ≤ ε) (f g : Lp ℂ ∞ torusHaar)
    (hfs : ∀ᵐ x ∂torusHaar, x ∉ Q.carrier → f x = 0) (m : ℤ) :
    ‖⟪prefixSpectrum f ((Lp.memLp f).mono_exponent le_top) m,fourierVector g ((Lp.memLp g).mono_exponent le_top)⟫_ℂ‖ ≤
      Real.sqrt (arcEnergy f univ)*Real.sqrt (arcEnergy g (localizationDilation ε Γ • Q.carrier)) +
      Real.sqrt (2*ε*‖f‖*arcMass f univ)*Real.sqrt (arcEnergy g univ)+(16*Real.pi/Γ*‖g‖)*arcMass f univ :=
  half_line_localization_ae Q hε hε' hΓ (norm_nonneg _) (norm_nonneg _) hsmall _ _ hfs (linfty_bound f) (linfty_bound g) m

end Littlewood
