module

public import Littlewood.HeavySelection

@[expose] public section

/-! Square-summable frequency vectors, finite restrictions and Fourier prefixes. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace Littlewood

abbrev SpectralVector := lp (fun _ : ℤ => ℂ) 2

def maskVector (X : Finset ℤ) (w : ℤ → ℂ) : SpectralVector := ∑ n ∈ X, lp.single 2 n (w n)

theorem maskVector_apply (X : Finset ℤ) (w : ℤ → ℂ) (n : ℤ) :
    maskVector X w n = if n ∈ X then w n else 0 := by
  simp only [maskVector,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single,Finset.piecewise]

theorem maskVector_norm (X : Finset ℤ) (w : ℤ → ℂ) :
    ‖maskVector X w‖^2 = ∑ n ∈ X, ‖w n‖^2 := by
  simpa [maskVector] using lp.norm_sum_single (p := (2:ENNReal)) (by norm_num) w X

theorem maskVector_inner (v : SpectralVector) (X : Finset ℤ) (w : ℤ → ℂ) :
    inner (𝕜 := ℂ) v (maskVector X w) = inner (𝕜 := ℂ) (maskVector X v) (maskVector X w) := by
  unfold maskVector
  simp only [inner_sum,lp.inner_single_right]
  apply sum_congr rfl; intro n hn
  change _ = inner (𝕜 := ℂ) (maskVector X v n) (w n)
  rw [maskVector_apply,if_pos hn]

theorem maskVector_inner_bound (v : SpectralVector) (X : Finset ℤ) (w : ℤ → ℂ)
    {A B : ℝ} (ha : (∑ n ∈ X, ‖v n‖^2) ≤ A) (hb : (∑ n ∈ X, ‖w n‖^2) ≤ B) :
    ‖inner (𝕜 := ℂ) v (maskVector X w)‖ ≤ sqrt A * sqrt B := by
  rw [maskVector_inner]
  apply (norm_inner_le_norm ..).trans
  exact mul_le_mul (Real.le_sqrt_of_sq_le ((maskVector_norm X v).le.trans ha))
    (Real.le_sqrt_of_sq_le ((maskVector_norm X w).le.trans hb)) (norm_nonneg _) (sqrt_nonneg _)

theorem maskVector_orthogonal (X Y : Finset ℤ) (w : ℤ → ℂ) (h : Disjoint X Y) :
    inner (𝕜 := ℂ) (maskVector X w) (maskVector Y w) = 0 := by
  change inner (𝕜 := ℂ) _ (∑ n ∈ Y, lp.single 2 n (w n)) = _
  rw [inner_sum]
  apply sum_eq_zero; intro n hn
  rw [lp.inner_single_right,maskVector_apply,if_neg (fun hx => Finset.disjoint_left.mp h hx hn),inner_zero_left]

theorem partial_vector_energy (v : SpectralVector) (X : Finset ℤ) : (∑ n ∈ X, ‖v n‖^2) ≤ ‖v‖^2 := by
  have hs : HasSum (fun n : ℤ => ‖v n‖^2) (‖v‖^2) := by simpa using lp.hasSum_norm (p := 2) (by norm_num) v
  exact (hs.summable.sum_le_tsum X (fun n _ => sq_nonneg _)).trans_eq hs.tsum_eq

def prefixSpectrum (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (m : ℤ) : SpectralVector := by
  refine ⟨fun n => if n ≤ m then fourierCoeff f n else 0,memℓp_gen' (C := ∫ x, ‖f x‖^2 ∂torusHaar) ?_⟩
  intro X
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply le_trans _ (bessel_finite X hf)
  exact sum_le_sum fun n _ => by split <;> simp [sq_nonneg]

theorem prefixFit_of_vector_error {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (m : ℤ)
    (X : Finset ℤ) (b : ℤ → ℤ) {A : ℝ}
    (h : ‖prefixSpectrum f hf m-maskVector X (fun n => (b n:ℂ))‖^2 ≤ A) :
    PrefixFit f (fun n => if n ∈ X then b n else 0) m A := by
  intro Y hY
  apply le_trans _ h
  apply le_trans _ (partial_vector_energy _ Y)
  apply sum_le_sum; intro n hn
  change _ ≤ ‖(if n ≤ m then fourierCoeff f n else 0)-maskVector X (fun j => (b j:ℂ)) n‖^2
  rw [if_pos (hY n hn),maskVector_apply]
  by_cases hnX : n ∈ X <;> simp [hnX]

end Littlewood
