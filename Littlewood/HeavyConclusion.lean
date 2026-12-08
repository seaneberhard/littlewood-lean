module

public import Littlewood.ClassSelection

@[expose] public section

/-! Select the partition in Lemma 3.13 directly from the class functions.
The total discrepancy is given before the winner is chosen. -/
noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace
namespace Littlewood

private theorem assigned_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (X : Finset ℤ)
    (w : ℤ → ℂ) (g : ℤ → ι) (hg : ∀ n ∈ X, g n ∈ I) :
    (∑ i ∈ I, assignedVector X w g i) = maskVector X w := by
  ext n
  simp only [lp.coeFn_sum,Finset.sum_apply,assignedVector,maskVector_apply,mem_filter]
  by_cases hn : n ∈ X
  · simp [hn,hg n hn,Finset.sum_ite_eq]
  · simp [hn]

private theorem nonempty_classes {ι : Type*} (I : Finset ι) (X : Finset ℤ) (w : ℤ → ℂ)
    (v : ι → SpectralVector) (z : SpectralVector) {t R Z : ℝ} (ht : t ≤ ∑ n ∈ X, ‖w n‖^2)
    (hR : ‖((∑ i ∈ I, v i)+z)-maskVector X w‖^2 ≤ R) (hZ : (∑ n ∈ X, ‖z n‖^2) ≤ Z)
    (hsmall : 2*R+2*Z < t) : I.Nonempty := by
  by_contra hI
  rw [not_nonempty_iff_eq_empty.mp hI,sum_empty,zero_add] at hR
  let d := z-maskVector X w
  have hp (n) (hn : n ∈ X) : ‖w n‖^2 ≤ 2*‖d n‖^2+2*‖z n‖^2 := by
    have hd : w n = z n-d n := by
      change w n = z n-(z n-maskVector X w n)
      rw [maskVector_apply,if_pos hn,sub_sub_cancel]
    calc
      _ = ‖z n-d n‖^2 := congrArg (fun x : ℂ => ‖x‖^2) hd
      _ ≤ _ := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (z n) (d n)) 2, sq_nonneg (‖z n‖-‖d n‖)]
  have h := ht.trans (sum_le_sum hp)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  linarith only [h,hsmall,hZ,(partial_vector_energy d X).trans hR]

/-- Once the analytic bounds for the light-class functions and the remainder
are available, some class meets the heavy threshold. The winner map, the
nonemptiness of its range, and both prefix-fit estimates are derived here. -/
theorem heavy_class_selection {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (X : Finset ℤ) (w : ℤ → ℤ) (m : ℤ) (f : ι → Torus → ℂ)
    (hf : ∀ i, MemLp (f i) 2 torusHaar) (z : SpectralVector) {l t u e B R V Z L α D : ℝ}
    (hl : 1 ≤ l) (hX : ∀ n ∈ X, n ≤ m) (hu : 0 ≤ u) (hα : 0 ≤ α)
    (hB : (∑ n ∈ X, (w n:ℝ)^2) ≤ B) (henergy : t ≤ ∑ n ∈ X, (w n:ℝ)^2)
    (hL : (∑ i ∈ I, ∫ x, ‖f i x‖ ∂torusHaar) ≤ L)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ n ∈ X, (‖fourierCoeff (f i) n‖*‖fourierCoeff (f j) n‖)^2) ≤ e)
    (hZ : (∑ n ∈ X, ‖z n‖^2) ≤ Z)
    (hglob : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖⟪prefixSpectrum (f i) (hf i) m,prefixSpectrum (f j) (hf j) m⟫_ℂ‖ ≤ u)
    (hV : ∀ i ∈ I, ‖⟪prefixSpectrum (f i) (hf i) m,z⟫_ℂ‖ ≤ V)
    (hR : ‖((∑ i ∈ I, prefixSpectrum (f i) (hf i) m)+z)-maskVector X (fun n => (w n:ℂ))‖^2 ≤ R)
    (hsmall : 2*R+2*Z < t)
    (hbound : R+2*((V+sqrt Z*sqrt B)+I.card*(u+2*sqrt (sqrt (X.card*e))*sqrt B)) ≤ α)
    (hD : 2*(2*R+2*Z)+2*(I.card:ℝ)^3*sqrt (X.card*e) ≤ D)
    (hbudget : 4*D+128*l*(1+α)*L < t) :
    ∃ i ∈ I, (1/(64*π))*log l ≤ ∫ x, ‖f i x‖ ∂torusHaar := by
  classical
  have hI := nonempty_classes I X (fun n => (w n:ℂ)) _ z
    (by simpa only [norm_int_complex_sq] using henergy) hR hZ hsmall
  choose g hmem hmax using fun n : ℤ => I.exists_max_image (fun i => ‖fourierCoeff (f i) n‖) hI
  apply heavy_class_of_correlations I X w g m f hf z hl hX hu hα hB henergy hL
    (fun n _ => ⟨hmem n,hmax n⟩) hcross hZ hglob hV _ hbound hD hbudget
  rw [sum_sub_distrib,assigned_sum I X _ g (fun n _ => hmem n)]
  convert hR using 2; abel_nf

end Littlewood
