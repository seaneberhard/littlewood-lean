module

public import Littlewood.ClassResiduals

@[expose] public section

/-! Derive both prefix errors and the heavy-class conclusion from the
correlation and remainder bounds in Section 3.2. -/
noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace
namespace Littlewood

private theorem total_assigned {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (w : ℤ → ℂ) (g : ℤ → ι) (n : ℤ) (hn : n ∈ X) (hg : g n ∈ I) :
    (∑ i ∈ I, assignedVector X w g i n) = w n := by
  simp only [assignedVector,maskVector_apply,mem_filter,hn,true_and]
  simp [Finset.sum_ite_eq,hg]

theorem sum_error_on_support {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (w : ℤ → ℂ) (g : ℤ → ι) (v : ι → SpectralVector) (z : SpectralVector)
    {R Z : ℝ} (hg : ∀ n ∈ X, g n ∈ I) (hZ : (∑ n ∈ X, ‖z n‖^2) ≤ Z)
    (hR : ‖(∑ i ∈ I, (v i-assignedVector X w g i))+z‖^2 ≤ R) :
    (∑ n ∈ X, ‖w n-∑ i ∈ I, v i n‖^2) ≤ 2*R+2*Z := by
  let d := (∑ i ∈ I, (v i-assignedVector X w g i))+z
  have hp (n) (hn : n ∈ X) : ‖w n-∑ i ∈ I, v i n‖^2 ≤ 2*‖d n‖^2+2*‖z n‖^2 := by
    have hd : w n-∑ i ∈ I, v i n = z n-d n := by
      simp only [d,lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_sub,Pi.sub_apply,
        Finset.sum_sub_distrib,total_assigned I X w g n hn (hg n hn)]
      abel
    rw [hd]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (z n) (d n)) 2,sq_nonneg (‖d n‖-‖z n‖)]
  apply (sum_le_sum hp).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ((partial_vector_energy d X).trans hR) (by norm_num))
    (mul_le_mul_of_nonneg_left hZ (by norm_num))

/-- Use the actual Fourier vectors of the supplied class functions. The assumptions
on z, v and their correlations are the analytic inputs of Lemma 3.13. Neither
of its two error conclusions is assumed. The scalar budgets are explicit. -/
theorem heavy_class_of_correlations {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (X : Finset ℤ) (w : ℤ → ℤ) (g : ℤ → ι) (m : ℤ) (f : ι → Torus → ℂ)
    (hf : ∀ i, MemLp (f i) 2 torusHaar) (z : SpectralVector) {l t u e B R V Z L α D : ℝ}
    (hl : 1 ≤ l) (hX : ∀ n ∈ X, n ≤ m) (hu : 0 ≤ u) (hα : 0 ≤ α)
    (hB : (∑ n ∈ X, (w n:ℝ)^2) ≤ B) (henergy : t ≤ ∑ n ∈ X, (w n:ℝ)^2)
    (hL : (∑ i ∈ I, ∫ x, ‖f i x‖ ∂torusHaar) ≤ L)
    (hw : ∀ n ∈ X, g n ∈ I ∧ ∀ i ∈ I, ‖fourierCoeff (f i) n‖ ≤ ‖fourierCoeff (f (g n)) n‖)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ n ∈ X, (‖fourierCoeff (f i) n‖*‖fourierCoeff (f j) n‖)^2) ≤ e)
    (hZ : (∑ n ∈ X, ‖z n‖^2) ≤ Z)
    (hglob : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖⟪prefixSpectrum (f i) (hf i) m,prefixSpectrum (f j) (hf j) m⟫_ℂ‖ ≤ u)
    (hV : ∀ i ∈ I, ‖⟪prefixSpectrum (f i) (hf i) m,z⟫_ℂ‖ ≤ V)
    (hR : ‖(∑ i ∈ I, (prefixSpectrum (f i) (hf i) m-assignedVector X (fun n => (w n:ℂ)) g i))+z‖^2 ≤ R)
    (hbound : R+2*((V+sqrt Z*sqrt B)+I.card*(u+2*sqrt (sqrt (X.card*e))*sqrt B)) ≤ α)
    (hD : 2*(2*R+2*Z)+2*(I.card:ℝ)^3*sqrt (X.card*e) ≤ D)
    (hbudget : 4*D+128*l*(1+α)*L < t) :
    ∃ i ∈ I, (1/(64*π))*log l ≤ ∫ x, ‖f i x‖ ∂torusHaar := by
  let v i := prefixSpectrum (f i) (hf i) m
  have he (i) (n) (hn : n ∈ X) : v i n = fourierCoeff (f i) n := if_pos (hX n hn)
  have hmix (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : i ≠ j) :
      ∑ n ∈ X, (‖v i n‖*‖v j n‖)^2 ≤ e := by
    apply le_trans _ (hcross i hi j hj hij)
    exact sum_le_sum fun n hn => by rw [he i n hn,he j n hn]
  have hres := class_residual_bound I X v z (fun n => (w n:ℂ)) g hu
    (fun n hn i hi => by rw [he i n hn,he (g n) n hn]; exact (hw n hn).2 i hi)
    (by simpa only [norm_int_complex_sq] using hB) hZ hglob hmix hV hR
  apply heavy_class_of_mixed_moments I X f w g m hX hl hα (fun i _ => hf i) hw _ _
    (fun i hi j hj => hcross i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm) henergy hL
    (lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hD (by norm_num)) _) hbudget)
  · intro i hi
    have h := prefixFit_of_vector_error (hf i) m (X.filter (fun n => g n = i)) w ((hres i hi).trans hbound)
    simpa only [mem_filter] using h
  · apply le_trans _ (sum_error_on_support I X _ g v z (fun n hn => (hw n hn).1) hZ hR)
    apply sum_le_sum; intro n hn
    rw [show (∑ i ∈ I, v i n) = ∑ i ∈ I, fourierCoeff (f i) n from sum_congr rfl fun i _ => he i n hn]

end Littlewood
