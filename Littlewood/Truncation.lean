module

public import Littlewood.Spectrum
public import Littlewood.Outer

@[expose] public section

/-! Construct the one-sided multiplier and truncate the exponential sum as in
Lemma 3.3. All assertions here concern the exact Fourier sum. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

private theorem clipped_amplitude (a r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) :
    (2/3:ℝ)*min a r ≤ exp (-kernel a r/2)*a ∧ exp (-kernel a r/2)*a ≤ min a r := by
  let v := exp (-kernel a r/2)*a
  have hv : 0 ≤ v := mul_nonneg (exp_pos _).le ha
  have hpos : 0 < 1+(a/r)^2 := by positivity
  have he : (exp (-kernel a r/2))^2 = (1+(a/r)^2)⁻¹ := by
    rw [← exp_nat_mul]; norm_num
    rw [show 2*(-kernel a r/2) = -kernel a r by ring, exp_neg, kernel, exp_log hpos]
  have hid : v^2*(r^2+a^2) = a^2*r^2 := by
    dsimp [v]; rw [mul_pow,he]; field_simp
  have h₁ : v ≤ a := by
    dsimp [v]
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
      (by linarith [kernel_nonneg a r] : -kernel a r/2 ≤ 0)) ha
  have h₂ : v ≤ r := by
    by_cases ha' : a = 0
    · subst a; simp [v,hr.le]
    have hl : v^2*a^2 ≤ r^2*a^2 := by nlinarith only [hid,mul_nonneg (sq_nonneg v) (sq_nonneg r)]
    exact (sq_le_sq₀ hv hr.le).mp ((mul_le_mul_iff_left₀ (sq_pos_of_ne_zero ha')).mp hl)
  refine ⟨?_,le_min h₁ h₂⟩
  have hmid : (min a r)^2 ≤ 2*v^2 := by
    rcases le_total a r with h | h
    · rw [min_eq_left h]
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
      nlinarith only [hid,mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha hr.le).mpr h) (sq_nonneg v)]
    · rw [min_eq_right h]
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (hr.trans_le h))).mp
      nlinarith only [hid,mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le ha).mpr h) (sq_nonneg v)]
  have hm : 0 ≤ min a r := le_min ha hr.le
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) hm) hv).mp (by nlinarith only [hmid,sq_nonneg v])

def levelSet (A : Finset ℤ) (c : ℝ) := {x : Torus | c ≤ ‖positiveSum A x‖}
def truncatedSum (A : Finset ℤ) (u : C(Torus,ℂ)) (c : ℝ) (x : Torus) : ℂ :=
  (levelSet A c).indicator (fun y => u y*positiveSum A y) x

theorem levelSet_measurable (A : Finset ℤ) (c : ℝ) : MeasurableSet (levelSet A c) :=
  measurableSet_le measurable_const (positiveSum A).continuous.norm.measurable

theorem levelSet_bound (A : Finset ℤ) {c : ℝ} (hc : 0 < c) :
    torusHaar.real (levelSet A c) ≤ c*density A c/(c*log 2) := by
  rw [← mass_circle]
  exact superlevel_measure _ (positiveSum A).continuous.measurable
    (((positiveSum A).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hc

theorem truncatedSum_memLp (A : Finset ℤ) (u : C(Torus,ℂ)) (c : ℝ) :
    MemLp (truncatedSum A u c) 2 torusHaar :=
  ((u*(positiveSum A)).continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)).indicator (levelSet_measurable _ _).nullMeasurableSet

/-- The one-sided factor at the high cutoff. The factor 9 absorbs an arbitrarily
small uniform error in the logarithmic modulus before exponentiation. -/
theorem cutoff_factor (A : Finset ℤ) {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hmass : r*density A r ≤ 7*B) :
    ∃ u : C(Torus,ℂ), (∀ n : ℤ, n < 0 → fourierCoeff u n = 0) ∧
      (∀ x, ‖u x‖ ≤ 1) ∧ (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ 9*B/r ∧
      ∀ x, (1/2:ℝ)*min ‖positiveSum A x‖ r ≤ ‖u x*positiveSum A x‖ ∧
        ‖u x*positiveSum A x‖ ≤ min ‖positiveSum A x‖ r := by
  let F : C(Torus,ℝ) := ⟨fun x => kernel ‖positiveSum A x‖ r, by
    unfold kernel; apply Continuous.log (by fun_prop); intro x; positivity⟩
  let ε := min (1/4:ℝ) (B/r)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hB hr)
  obtain ⟨u,hu,hamp,herr⟩ := continuous_outer_approx F (fun x => kernel_nonneg _ _) hε
  have hnorm (x) := (hamp x).2.trans (Real.exp_le_one_iff.mpr
    (by have : 0 ≤ F x := kernel_nonneg _ _; linarith))
  refine ⟨u,hu,hnorm,?_,fun x => ?_⟩
  · change (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ (∫ x, kernel ‖positiveSum A x‖ r ∂torusHaar) + 2*ε at herr
    rw [density_circle] at herr
    apply (le_div_iff₀ hr).mpr
    nlinarith only [mul_le_mul_of_nonneg_right herr hr.le,hmass,
      (le_div_iff₀ hr).mp (show ε ≤ B/r from min_le_right _ _)]
  · let a := ‖positiveSum A x‖
    let v := exp (-F x/2)*a
    have hclip := clipped_amplitude a r (norm_nonneg _) hr
    have hl : (2/3:ℝ)*min a r ≤ v := hclip.1
    have hv : 0 ≤ v := by dsimp [v,a]; positivity
    have hu₁ := (hamp x).1
    rw [exp_sub,div_eq_mul_inv,← exp_neg] at hu₁
    have he : 3/4 ≤ exp (-ε) := by linarith [Real.add_one_le_exp (-ε),show ε ≤ 1/4 from min_le_left _ _]
    rw [norm_mul]
    refine ⟨?_,(mul_le_mul_of_nonneg_right (hamp x).2 (norm_nonneg _)).trans hclip.2⟩
    have hh := mul_le_mul_of_nonneg_right hu₁ (show 0 ≤ a by exact norm_nonneg _)
    change _ ≤ ‖u x‖*a
    dsimp [v] at hl hv
    nlinarith only [hl,hh,mul_le_mul_of_nonneg_right he hv]

end Littlewood
