module

public import Littlewood.StrongAsymptotic
public import Littlewood.GeneralReconstruction
public import Littlewood.ClippedScales
public import Littlewood.LocalScaleChoice

@[expose] public section

/-! Proposition 4.3. Induction on the integer part of N/t implements
the minimal-counterexample argument without a compactness assumption
on the space of competitors. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

/-- The sharp logarithmic term of Proposition 2.27 for arbitrary L² data. -/
theorem progression_lower_proved (m : ℕ) :
    ∃ D : ℝ, ∀ (A : Finset ℤ) (P : ProgressionSum) (f : Torus → ℂ) (t : ℝ),
      MemLp f 2 torusHaar → P.length ≤ m → 1 ≤ t → (errorEnergy A P:ℝ) ≤ t →
      (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
      sharpConstant*max 0 (log ((A.card:ℝ)/t))-D ≤ ∫ x, ‖f x‖ ∂torusHaar :=
  progression_lower_of_linked_windows (linkedWindowLower_of_commonStep (commonStep_of_intervals intervalWindowLower_proved)) m

private theorem additive_induction_step (ν : ℕ) (hv : 2 ≤ ν)
    (rec : ∀ (A : Finset ℤ) (f : Torus → ℂ) (s : ℝ), A.Nonempty → MemLp f 2 torusHaar → (ν:ℝ) ≤ s →
      (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ s/ν →
      (∀ x y : ℝ,s/ν ≤ x → x<s → s<y → y ≤ ν*s → (∫ u in Icc x y,circleDensity f u) ≤ 200*(log y-log x)) →
      ∃ P : ProgressionSum, admissible A.card ν P ∧ (errorEnergy A P:ℝ) ≤ ν*s)
    {D C : ℝ} (hD : C+sharpConstant*log (exp 1*(ν:ℝ)^4) ≤ D)
    (low : ∀ (A : Finset ℤ) (P : ProgressionSum) (f : Torus → ℂ) (t : ℝ),
      MemLp f 2 torusHaar → P.length ≤ ν → 1 ≤ t → (errorEnergy A P:ℝ) ≤ t →
      (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
      sharpConstant*max 0 (log ((A.card:ℝ)/t))-C ≤ ∫ x, ‖f x‖ ∂torusHaar)
    (A : Finset ℤ) (hA : A.Nonempty) (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hm : Measurable f)
    {t : ℝ} (ht : 1 ≤ t) (err : (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t)
    (localB : LocalDeficitBound A D t) :
    sharpConstant*log ((A.card:ℝ)/t)-D ≤ ∫ x, ‖f x‖ ∂torusHaar := by
  apply le_of_not_gt; intro bad
  let v : ℝ := ν
  have hv₁ : 1 ≤ v := by dsimp only [v]; exact_mod_cast (by omega : 1 ≤ ν)
  have hv₀ := zero_lt_one.trans_le hv₁
  have ht₀ := zero_lt_one.trans_le ht
  let V := exp 1*v^4
  let T := V*t
  have hV : 1 ≤ V := by dsimp only [V]; exact one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (one_le_pow₀ hv₁)
  have hT : t ≤ T := le_mul_of_one_le_left ht₀.le hV
  have clip (r : ℝ) (hr : t ≤ r) := clippedMass_of_deficit A hA f hf ht₀ err bad localB hr
  have mass := kernel_window_of_clipped f hf hm ht₀ hT clip
  have hI := (integrable_kernel_prod (μ := torusHaar) f hm (hf.integrable (by norm_num))).integral_prod_right
  have locI : IntegrableOn (circleDensity f) (Icc t T) volume :=
    IntegrableOn.mono_set (μ := volume) (s := Icc t T) (t := Ioi 0) (f := circleDensity f) hI (fun _ h => ht₀.trans_le h.1)
  obtain ⟨s,hs,hvs,good⟩ := good_local_scale (circleDensity f) (fun _ => integral_nonneg (fun _ => kernel_nonneg ..)) ht₀ hv₁ locI mass
  have hfit := err.trans ((le_div_iff₀ hv₀).mpr (by simpa [mul_comm] using hs))
  obtain ⟨P,hP,he⟩ := rec A f s hA hf ((le_mul_of_one_le_right hv₀.le ht).trans hs) hfit good
  have lb := low A P f T hf hP.1 (ht.trans hT) (he.trans hvs) (err.trans hT)
  have pos := (zero_lt_one.trans_le hV)
  have nr : (A.card:ℝ)/T=((A.card:ℝ)/t)/V := by dsimp only [T]; ring
  have logid : log ((A.card:ℝ)/T)=log ((A.card:ℝ)/t)-log V := by
    rw [nr,log_div (div_pos (by exact_mod_cast Finset.card_pos.mpr hA) ht₀).ne' pos.ne']
  have lc := mul_le_mul_of_nonneg_left (le_max_right 0 (log ((A.card:ℝ)/T))) sharpConstant_pos.le
  rw [logid] at lc lb; change C+sharpConstant*log V ≤ D at hD
  linarith only [lb,lc,hD,bad]

/-- Proposition 4.3 in its full L² form. The additive constant is absolute. -/
theorem sharp_additive_lower (gr : PrimeGreenRuzsa) :
    ∃ D : ℝ, 0<D ∧ ∀ (A : Finset ℤ) (f : Torus → ℂ) (t : ℝ), A.Nonempty →
      MemLp f 2 torusHaar → 1 ≤ t → (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
      sharpConstant*log ((A.card:ℝ)/t)-D ≤ ∫ x,‖f x‖ ∂torusHaar := by
  obtain ⟨ν,hv,rec⟩ := generalReconstruction_of_primeGreenRuzsa gr 200 (by norm_num)
  obtain ⟨C,low⟩ := progression_lower_proved ν
  let D := max (C+sharpConstant*log (exp 1*(ν:ℝ)^4)) (1+sharpConstant*log 2)
  have h₂ : 1+sharpConstant*log 2 ≤ D := le_max_right .. 
  refine ⟨D,(add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg sharpConstant_pos.le (log_nonneg (by norm_num)))).trans_le h₂,?_⟩
  intro A f t hA hf ht err
  generalize hk : ⌊(A.card:ℝ)/t⌋₊=k
  induction k using Nat.strong_induction_on generalizing f t with
  | ind k ih =>
    have ht₀ := zero_lt_one.trans_le ht
    have npos : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr hA
    by_cases small : (A.card:ℝ)/t ≤ 2
    · have hc := mul_le_mul_of_nonneg_left (log_le_log (div_pos npos ht₀) small) sharpConstant_pos.le
      exact (by linarith only [hc,h₂] : _ ≤ (0:ℝ)).trans (integral_nonneg (fun _ => norm_nonneg _))
    have localB : LocalDeficitBound A D t := by
      intro g u hg hu he
      have hup : 0 < u := (by linarith : 0 < 2*t).trans_le hu
      have hdiv := div_le_div_of_nonneg_left npos.le (by linarith : 0 < 2*t) hu
      have half : (A.card:ℝ)/u ≤ ((A.card:ℝ)/t)/2 := hdiv.trans_eq (by ring)
      have hfloor := Nat.floor_le (div_nonneg npos.le hup.le)
      have hr : ((⌊(A.card:ℝ)/u⌋₊+1:ℕ):ℝ) ≤ (A.card:ℝ)/t := by
        rw [Nat.cast_add_one]; linarith only [half,hfloor,lt_of_not_ge small]
      have less : ⌊(A.card:ℝ)/u⌋₊ < k := by rw [← hk]; exact (Nat.le_floor hr : _+1 ≤ _)
      exact ih _ less g u hg (by linarith) he rfl
    let g := hf.aestronglyMeasurable.mk f
    have he : f =ᵐ[torusHaar] g := hf.aestronglyMeasurable.ae_eq_mk
    have ee : (∫ x,‖positiveSum A x-g x‖^2 ∂torusHaar)=(∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) :=
      integral_congr_ae (he.symm.mono (fun _ e => by simp only [e]))
    have lb := additive_induction_step ν hv rec (le_max_left ..) low A hA g (hf.ae_eq he) hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable ht (ee.le.trans err) localB
    exact lb.trans_eq (integral_congr_ae (he.symm.mono (fun _ e => by simp only [e])))

/-- In particular there is a uniform additive error for all finite integer sets. -/
theorem strong_additive_of_primeGreenRuzsa (gr : PrimeGreenRuzsa) :
    ∃ D : ℝ, 0<D ∧ ∀ A : Finset ℤ,A.Nonempty → sharpConstant*log A.card-D ≤ fourierL1 A := by
  obtain ⟨D,hD,h⟩ := sharp_additive_lower gr
  refine ⟨D,hD,?_⟩; intro A hA
  simpa only [div_one,mass_positiveSum] using h A (positiveSum A) 1 hA (cm_l2 _) le_rfl (by simp)

end Littlewood
