module

public import Littlewood.LocalizationDecay

@[expose] public section

/-! The application of (3.1) to the damped remainder in Lemma 3.13(a). -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Pointwise
namespace Littlewood

def dampedRemainder (qs : List ThickProgression) (Y : Torus → ℂ) (H : List ℤ) (x : Torus) :=
  multiplier H x * remainder qs Y x

theorem dampedRemainder_memLp {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) (qs : List ThickProgression) (H : List ℤ) :
    MemLp (dampedRemainder qs Y H) 2 torusHaar := by
  have hi := hY.indicator (covered_measurable qs).compl.nullMeasurableSet
  apply hi.of_le_mul ((multiplier H).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) (c := (2:ℝ)^H.length)
  apply ae_of_all; intro x; change ‖multiplier H x*remainder qs Y x‖ ≤ _
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (multiplier_bound H x) (norm_nonneg _)

theorem dampedRemainder_energy {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) (qs : List ThickProgression)
    {p : ℕ} {H : List ℤ} (hlen : H.length ≤ p) (I : Set Torus) :
    arcEnergy (dampedRemainder qs Y H) I ≤ ((2:ℝ)^p)^2*partEnergy Y (I \ covered qs) := by
  let S := (covered qs)ᶜ
  have hs : MeasurableSet S := (covered_measurable qs).compl
  have e (x : Torus) : ‖dampedRemainder qs Y H x‖^2 = S.indicator (fun y => ‖multiplier H y*Y y‖^2) x := by
    by_cases hx : x ∈ covered qs <;> simp [dampedRemainder,remainder,S,hx]
  have hp (x : Torus) : ‖multiplier H x‖ ≤ (2:ℝ)^p := (multiplier_bound H x).trans (pow_le_pow_right₀ (by norm_num) hlen)
  have hm : MemLp (fun x => multiplier H x*Y x) 2 torusHaar :=
    hY.of_le_mul ((multiplier H).continuous.aestronglyMeasurable.mul hY.aestronglyMeasurable) (c := (2:ℝ)^p)
      (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _))
  simp only [arcEnergy,e,setIntegral_indicator hs]
  change (∫ x in I \ covered qs, ‖multiplier H x*Y x‖^2 ∂torusHaar) ≤ _
  rw [partEnergy,← integral_const_mul]
  apply integral_mono (hm.integrable_norm_pow (p := 2) (by decide)).integrableOn
    (((hY.integrable_norm_pow (p := 2) (by decide)).const_mul _).integrableOn)
  intro x; change ‖multiplier H x*Y x‖^2 ≤ _; rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp x) 2) (sq_nonneg _)

theorem remainder_prefix_bound (P : ℕ → ThickProgression) (qs : ℕ → List ThickProgression)
    (Y : ℕ → Torus → ℂ) (t : ℕ → ℝ) {J p : ℕ} {A B K κ σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop) (hc : ∀ᶠ n in atTop, (P n).controlled J (t n))
    (hY : ∀ n, MemLp (Y n) 2 torusHaar) (hyB : ∀ n x, ‖Y n x‖ ≤ K*t n) (hyE : ∀ n, arcEnergy (Y n) univ ≤ B*t n)
    (hres : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ Q : ThickProgression, Q.controlled j (t n) →
      partEnergy (Y n) (Q.carrier \ covered (qs n)) < κ*t n) :
    ∀ᶠ n in atTop, ∀ (f : Torus → ℂ) (hf : MemLp f 2 torusHaar),
      Function.support f ⊆ (P n).carrier → (∀ x, ‖f x‖ ≤ K*t n) →
      arcMass f univ ≤ A → arcEnergy f univ ≤ B*t n → ∀ (H : List ℤ), H.length ≤ p → ∀ m : ℤ,
      ‖⟪prefixSpectrum f hf m,fourierVector (dampedRemainder (qs n) (Y n) H) (dampedRemainder_memLp (hY n) _ _)⟫_ℂ‖ ≤
      ((2:ℝ)^p*Real.sqrt (B*κ)+σ)*t n := by
  let factor := (2:ℝ)^p
  have hfactor : 1 ≤ factor := one_le_pow₀ (by norm_num)
  have hfactor0 : 0 < factor := zero_lt_one.trans_le hfactor
  obtain ⟨q,hq,h⟩ := localization_budget hA (mul_pos (sq_pos_of_pos hfactor0) hB) (mul_pos hfactor0 hK) hσ
  obtain ⟨T,hT⟩ := h J
  obtain ⟨j,hj⟩ := ThickProgression.dilate_controlled J (q-1)
  filter_upwards [hc,htop.eventually_ge_atTop T,hres j] with n hn htT hlocal
  intro f hf hs hfb hm he H hlen m
  let g := dampedRemainder (qs n) (Y n) H
  have hg := dampedRemainder_memLp (hY n) (qs n) H
  have hgb (x : Torus) : ‖g x‖ ≤ (factor*K)*t n := by
    have hrem : ‖remainder (qs n) (Y n) x‖ ≤ K*t n := by
      by_cases hx : x ∈ covered (qs n) <;> simp [remainder,hx,hyB,mul_nonneg hK.le (ht n).le]
    change ‖multiplier H x*remainder (qs n) (Y n) x‖ ≤ _; rw [norm_mul]; rw [mul_assoc]
    exact mul_le_mul ((multiplier_bound H x).trans (pow_le_pow_right₀ (by norm_num) hlen)) hrem (norm_nonneg _) hfactor0.le
  have hglobal : arcEnergy g univ ≤ (factor^2*B)*t n := by
    have hle : partEnergy (Y n) (univ \ covered (qs n)) ≤ arcEnergy (Y n) univ := by
      rw [arcEnergy,setIntegral_univ]; exact setIntegral_le_integral ((hY n).integrable_norm_pow (p := 2) (by decide)) (ae_of_all _ fun x => sq_nonneg _)
    rw [mul_assoc]; exact (dampedRemainder_energy (hY n) _ hlen _).trans (mul_le_mul_of_nonneg_left (hle.trans (hyE n)) (sq_nonneg _))
  have hdil : q • (P n).carrier = ((P n).dilate (q-1)).carrier := by
    conv_lhs => rw [show q = (q-1)+1 by omega]; rw [ThickProgression.sumset_carrier_dilate]
  have hpart := hlocal _ (hj (P n) _ (ht n).le hn (P n).volume_pos)
  have hlocal' : arcEnergy g (q • (P n).carrier) ≤ (factor^2*κ)*t n := by
    rw [hdil,mul_assoc]; exact (dampedRemainder_energy (hY n) _ hlen _).trans (mul_le_mul_of_nonneg_left hpart.le (sq_nonneg _))
  have hfb' (x : Torus) := (hfb x).trans (le_mul_of_one_le_left (mul_nonneg hK.le (ht n).le) hfactor)
  have H' := hT (P n) (t n) (factor^2*κ) B (ht n) htT hn.2 (mul_nonneg (sq_nonneg _) hκ) hB.le f g hf hg hs
    (fun x => by simpa [mul_assoc] using hfb' x) hgb hm he hglobal hlocal' m
  rwa [show B*(factor^2*κ) = factor^2*(B*κ) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hfactor0.le] at H'

end Littlewood
