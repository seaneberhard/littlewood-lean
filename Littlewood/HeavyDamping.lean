module

public import Littlewood.ShiftLaw

@[expose] public section

/-! Expected suppression on the heavy classes by the product of the
actual differences. The estimate uses only the one-coordinate marginals. -/
noncomputable section
open MeasureTheory Finset Set
namespace Littlewood

def shiftProductLaw {k : ℕ} (p : Fin k → PMF ℤ) : Measure (Fin k → ℤ) :=
  Measure.pi fun i => (p i).toMeasure

instance {k : ℕ} (p : Fin k → PMF ℤ) : IsProbabilityMeasure (shiftProductLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i => (p i).toMeasure))

theorem shiftProductLaw_eval {k : ℕ} (p : Fin k → PMF ℤ) (i : Fin k) :
    Measure.map (fun h : Fin k → ℤ => h i) (shiftProductLaw p) = (p i).toMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi (fun j : Fin k => (p j).toMeasure) ((Function.eval i : (Fin k → ℤ) → ℤ) ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ,Measure.pi_pi,Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Function.update_of_ne hji]
  · simp

private theorem factor_bound (h : ℤ) (y : Torus) : ‖1-fourier h y‖ ≤ 2 := by
  simpa only [norm_one,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier h y)

theorem multiplier_ofFn {k : ℕ} (h : Fin k → ℤ) (y : Torus) :
    multiplier (List.ofFn h) y = ∏ i, (1-fourier (h i) y) := by
  induction k with
  | zero => simp [multiplier]
  | succ k ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    change (1-fourier (h 0) y)*multiplier (List.ofFn _) y = _
    rw [ih]

theorem multiplier_factor_sq {k : ℕ} (h : Fin k → ℤ) (i : Fin k) (y : Torus) :
    ‖multiplier (List.ofFn h) y‖^2 ≤ 4^(k-1)*‖1-fourier (h i) y‖^2 := by
  classical
  let b (j : Fin k) := ‖1-fourier (h j) y‖^2
  rw [multiplier_ofFn,norm_prod,← Finset.prod_pow]
  change ∏ j, b j ≤ _*b i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∏ _j ∈ (univ.erase i), (4:ℝ) := prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (factor_bound (h j) y) 2).trans_eq (by norm_num))
    _ = _ := by simp

private theorem weighted_factor_energy {k : ℕ} (p : Fin k → PMF ℤ) (i : Fin k)
    {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) {Q : Set Torus} (hs : Function.support Y ⊆ Q)
    {a : ℝ} (ha : ∀ y ∈ Q, (∫ n, ‖1-fourier n y‖^2 ∂(p i).toMeasure) ≤ a) :
    (∫ h, ∫ y, ‖1-fourier (h i) y‖^2*‖Y y‖^2 ∂torusHaar ∂shiftProductLaw p) ≤
      a*∫ y, ‖Y y‖^2 ∂torusHaar := by
  let f (y : Torus) (n : ℤ) := ‖1-fourier n y‖^2*‖Y y‖^2
  have e (n : ℤ) (y : Torus) : ‖1-fourier n y‖^2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (factor_bound n y) 2).trans_eq (by norm_num)
  have hbase := hY.integrable_norm_pow (p := 2) (by decide)
  have hI : Integrable (Function.uncurry f) (torusHaar.prod (p i).toMeasure) := by
    have hm : Measurable (fun z : Torus × ℤ => ‖1-fourier z.2 z.1‖^2) :=
      measurable_from_prod_countable_left fun n => ((continuous_const.sub (fourier n).continuous).norm.pow 2).measurable
    apply (hbase.mul_prod (integrable_const (μ := (p i).toMeasure) (4:ℝ))).mono' (hm.aestronglyMeasurable.mul hbase.aestronglyMeasurable.comp_fst)
    apply ae_of_all; intro z
    change ‖‖1-fourier z.2 z.1‖^2*‖Y z.1‖^2‖ ≤ ‖Y z.1‖^2*4
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm _ 4]
    exact mul_le_mul_of_nonneg_right (e _ _) (sq_nonneg _)
  have hmap := integral_map (μ := shiftProductLaw p) (measurable_pi_apply i).aemeasurable
    (f := fun n : ℤ => ∫ y, f y n ∂torusHaar) (measurable_of_countable _).aestronglyMeasurable
  rw [shiftProductLaw_eval] at hmap
  change (∫ h, ∫ y, f y (h i) ∂torusHaar ∂shiftProductLaw p) ≤ _
  rw [← hmap,← integral_integral_swap hI,← integral_const_mul]
  apply integral_mono hI.integral_prod_left (hbase.const_mul a)
  intro y; change (∫ n, ‖1-fourier n y‖^2*‖Y y‖^2 ∂(p i).toMeasure) ≤ a*‖Y y‖^2
  rw [integral_mul_const]
  by_cases hy : y ∈ Q
  · exact mul_le_mul_of_nonneg_right (ha y hy) (sq_nonneg _)
  · have hz : Y y = 0 := not_ne_iff.mp fun h => hy (hs h)
    simp [hz]

/-- Product-law version of the heavy-class expectation estimate in 3.12,
with factor 2·4^(k−1) ε when the transform is at least 1−ε. -/
theorem expected_heavy_damping {k : ℕ} (p : Fin k → PMF ℤ) (Y : Fin k → Torus → ℂ)
    (Q : Fin k → Set Torus) (hY : ∀ i, MemLp (Y i) 2 torusHaar) (hs : ∀ i, Function.support (Y i) ⊆ Q i)
    {ε : ℝ} (ha : ∀ i y, y ∈ Q i → 1-ε ≤ (shiftTransform (p i) y).re) :
    (∫ h, ∑ i, ∫ y, ‖multiplier (List.ofFn h) y*Y i y‖^2 ∂torusHaar ∂shiftProductLaw p) ≤
      (4^(k-1)*(2*ε)) * ∑ i, ∫ y, ‖Y i y‖^2 ∂torusHaar := by
  let A (h : Fin k → ℤ) (i : Fin k) := ∫ y, ‖multiplier (List.ofFn h) y*Y i y‖^2 ∂torusHaar
  let B (h : Fin k → ℤ) (i : Fin k) := ∫ y, ‖1-fourier (h i) y‖^2*‖Y i y‖^2 ∂torusHaar
  let E (i : Fin k) := ∫ y, ‖Y i y‖^2 ∂torusHaar
  have hi (i) := (hY i).integrable_norm_pow (p := 2) (by decide)
  have nonnegB (h i) : 0 ≤ B h i := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbf (h : Fin k → ℤ) (i : Fin k) (y : Torus) : ‖1-fourier (h i) y‖^2*‖Y i y‖^2 ≤ 4*‖Y i y‖^2 :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (factor_bound (h i) y) 2).trans_eq (by norm_num)) (sq_nonneg _)
  have hbi (h : Fin k → ℤ) (i : Fin k) : Integrable (fun y => ‖1-fourier (h i) y‖^2*‖Y i y‖^2) torusHaar :=
    ((hi i).const_mul 4).mono' (((continuous_const.sub (fourier (h i)).continuous).norm.pow 2).aestronglyMeasurable.mul (hi i).1)
      (ae_of_all _ fun y => (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).le.trans (hbf h i y))
  have hBi (i : Fin k) : Integrable (fun h => B h i) (shiftProductLaw p) := by
    apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable (4*E i) ?_).integrable le_rfl
    apply ae_of_all; intro h
    rw [Real.norm_of_nonneg (nonnegB h i)]
    exact (integral_mono (hbi h i) ((hi i).const_mul 4) (hbf h i)).trans_eq (integral_const_mul ..)
  have hAB (h i) : A h i ≤ 4^(k-1)*B h i := by
    rw [show 4^(k-1)*B h i = ∫ y, 4^(k-1)*(‖1-fourier (h i) y‖^2*‖Y i y‖^2) ∂torusHaar from (integral_const_mul ..).symm]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hbi h i).const_mul _)
    apply ae_of_all; intro y
    change ‖multiplier (List.ofFn h) y*Y i y‖^2 ≤ 4^(k-1)*(‖1-fourier (h i) y‖^2*‖Y i y‖^2)
    rw [norm_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (multiplier_factor_sq h i y) (sq_nonneg _)
  change (∫ h, ∑ i, A h i ∂shiftProductLaw p) ≤ _
  apply (integral_mono_of_nonneg (ae_of_all _ fun h => sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
    (integrable_finsetSum _ (fun i _ => (hBi i).const_mul ((4:ℝ)^(k-1))))
    (ae_of_all _ fun h => sum_le_sum fun i _ => hAB h i)).trans
  rw [integral_finsetSum _ (fun i _ => (hBi i).const_mul ((4:ℝ)^(k-1))),Finset.mul_sum]
  apply sum_le_sum; intro i _
  rw [integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply weighted_factor_energy p i (hY i) (hs i)
  intro y hy; rw [shift_factor_expectation]; linarith only [ha i y hy]

end Littlewood
