module

public import Littlewood.SeparatedShifts
public import Littlewood.ShiftSelection

@[expose] public section

/-! Remove the conditioning on all the other shifts in Lemma 3.12 for the
actual sums indexed by two different subsets of the heavy classes. -/
noncomputable section
open MeasureTheory Finset Set Filter
open scoped Pointwise InnerProductSpace
namespace Littlewood

def mixedMass (u v : SpectralVector) := ∑' n : ℤ, ‖u n‖^2*‖v n‖^2
def prefixPeak (u v : SpectralVector) := ⨆ c : ℤ, ‖⟪u,cutVector v c⟫_ℂ‖^2

theorem mixedMass_bounds (u v : SpectralVector) : 0 ≤ mixedMass u v ∧ mixedMass u v ≤ ‖u‖^2*‖v‖^2 := by
  have hp (n : ℤ) := mul_nonneg (sq_nonneg ‖u n‖) (sq_nonneg ‖v n‖)
  have hb (n : ℤ) : ‖u n‖^2*‖v n‖^2 ≤ ‖u‖^2*‖v n‖^2 :=
    mul_le_mul_of_nonneg_right (by simpa using partial_vector_energy u {n}) (sq_nonneg _)
  have hs := ((vector_energy v).mul_left (‖u‖^2)).summable
  exact ⟨tsum_nonneg hp,((hs.of_nonneg_of_le hp hb).tsum_le_tsum hb hs).trans_eq
    ((vector_energy v).mul_left _).tsum_eq⟩

theorem prefixPeak_bounds (u v : SpectralVector) : 0 ≤ prefixPeak u v ∧ prefixPeak u v ≤ ‖u‖^2*‖v‖^2 := by
  have h (c : ℤ) : ‖⟪u,cutVector v c⟫_ℂ‖^2 ≤ ‖u‖^2*‖v‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2).trans
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (cutVector_norm_le v c) (sq_nonneg _)
  exact ⟨(sq_nonneg _).trans (le_ciSup (f := fun c => ‖⟪u,cutVector v c⟫_ℂ‖^2)
    ⟨_,fun _ ⟨c,e⟩ => e.ge.trans (h c)⟩ (0:ℤ)),ciSup_le h⟩

private theorem subset_shift_insert {k : ℕ} (T : Finset (Fin (k+1))) (i : Fin (k+1)) (r : Fin k → ℤ) (a : ℤ) :
    (∑ j ∈ T, Fin.insertNth (α := fun _ => ℤ) i a r j) = (if i ∈ T then a else 0) + ∑ j ∈ T, Fin.insertNth (α := fun _ => ℤ) i 0 r j := by
  classical
  have hj (j : Fin (k+1)) : Fin.insertNth (α := fun _ => ℤ) i a r j = (if i=j then a else 0)+Fin.insertNth (α := fun _ => ℤ) i 0 r j := by
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨b,rfl⟩
    · simp
    · simp [(Fin.succAbove_ne i b).symm]
  rw [sum_congr rfl (fun j _ => hj j),sum_add_distrib]; simp

private theorem twice_modulated {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (s h : ℤ) :
    shiftedVector φ hφ (h+s) = shiftedVector (fun y => fourier s y*φ y) (memLp_modulate hφ s) h := by
  ext n
  rw [shiftedVector_apply,shiftedVector_apply,coeff_modulate]
  congr 1; omega

def subsetVector {k : ℕ} (φ : Torus → ℂ) (hφ : MemLp φ 2 torusHaar) (T : Finset (Fin k)) (h : Fin k → ℤ) :=
  shiftedVector φ hφ (∑ j ∈ T, h j)

/-- Integrate a one-coordinate estimate with the other shifts held fixed.
D may be the mixed fourth moment or the squared supremum of prefix pairings. -/
private theorem average_subset_bound {k : ℕ} (laws : Fin (k+1) → PMF ℤ) (T U : Finset (Fin (k+1)))
    {i : Fin (k+1)} (hi : i ∈ T) (hi' : i ∉ U) {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar)
    (D : SpectralVector → SpectralVector → ℝ) (hD : ∀ u v, 0 ≤ D u v ∧ D u v ≤ ‖u‖^2*‖v‖^2)
    {B : ℝ} (hbound : ∀ s z : ℤ,
      (∫ n, D (shiftedVector (fun y => fourier s y*φ y) (memLp_modulate hφ s) n) (shiftedVector φ hφ z)
        ∂(laws i).toMeasure) ≤ B) :
    (∫ h, D (subsetVector φ hφ T h) (subsetVector φ hφ U h) ∂shiftProductLaw laws) ≤ B := by
  let F (h : Fin (k+1) → ℤ) := D (subsetVector φ hφ T h) (subsetVector φ hφ U h)
  have hF : Integrable F (shiftProductLaw laws) := by
    apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable
      ((∫ y, ‖φ y‖^2 ∂torusHaar)*(∫ y, ‖φ y‖^2 ∂torusHaar)) ?_).integrable le_rfl
    apply ae_of_all; intro h
    have H := hD (subsetVector φ hφ T h) (subsetVector φ hφ U h)
    simpa only [F,Real.norm_of_nonneg H.1,subsetVector,shiftedVector_energy] using
      (Real.norm_of_nonneg H.1).le.trans H.2
  change (∫ h, F h ∂shiftProductLaw laws) ≤ B
  rw [integral_condition_shift laws i hF]
  have hn (r : Fin k → ℤ) : (∫ n, F (i.insertNth n r) ∂(laws i).toMeasure) ≤ B := by
    let s := ∑ j ∈ T, Fin.insertNth (α := fun _ => ℤ) i 0 r j
    let z := ∑ j ∈ U, Fin.insertNth (α := fun _ => ℤ) i 0 r j
    have he (n : ℤ) : F (i.insertNth n r) =
        D (shiftedVector (fun y => fourier s y*φ y) (memLp_modulate hφ s) n) (shiftedVector φ hφ z) := by
      dsimp only [F,subsetVector]
      rw [subset_shift_insert T i r n,subset_shift_insert U i r n,if_pos hi,if_neg hi',zero_add,twice_modulated]
    simp_rw [he]
    exact hbound (∑ j ∈ T, Fin.insertNth (α := fun _ => ℤ) i 0 r j) (∑ j ∈ U, Fin.insertNth (α := fun _ => ℤ) i 0 r j)
  apply (integral_mono_of_nonneg (ae_of_all _ fun r => integral_nonneg fun n => (hD _ _).1)
    (integrable_const B) (ae_of_all _ hn)).trans_eq
  simp

/-- With i in T minus U, a heavy coordinate independent of the others
supplies both little-o estimates uniformly on the product probability space. -/
theorem subset_correlation_decay {k : ℕ} (laws : ℕ → Fin (k+1) → PMF ℤ)
    (T U : Finset (Fin (k+1))) {i : Fin (k+1)} (hi : i ∈ T) (hi' : i ∉ U)
    (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J j : ℕ}
    (ht : ∀ n, 0 < t n) (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n ∧ m n ≤ j)
    (hp : ∀ n a, (laws n i a).toReal = waveWeight (m n • (Q n).carrier) a)
    {K A σ : ℝ} (hK : 0 < K) (hA : 0 < A) (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ (φ : Torus → ℂ) (hφ : MemLp φ 2 torusHaar),
      Function.support φ ⊆ (P n).carrier → (∀ y, ‖φ y‖ ≤ K*t n) → (∫ y, ‖φ y‖^2 ∂torusHaar) ≤ A*t n →
      (∫ h, mixedMass (subsetVector φ hφ T h) (subsetVector φ hφ U h) ∂shiftProductLaw (laws n)) ≤ σ*t n ∧
      (∫ h, prefixPeak (subsetVector φ hφ T h) (subsetVector φ hφ U h) ∂shiftProductLaw (laws n)) ≤ σ*(t n)^2 := by
  filter_upwards [same_class_correlation_decay P Q t ht hc hcross m hm (fun n => laws n i) hp hK hA hσ] with n hn
  intro φ hφ hs hL he
  have H (s z : ℤ) := hn (fun y => fourier s y*φ y) (memLp_modulate hφ s) (shiftedVector φ hφ z)
    (fun y hy => hs (fun h => hy (by simp [h]))) (fun y => by simpa only [norm_mul,norm_character,one_mul] using hL y)
    (by simpa only [norm_mul,norm_character,one_mul] using he) ((shiftedVector_energy hφ z).le.trans he)
  exact ⟨average_subset_bound (laws n) T U hi hi' hφ mixedMass mixedMass_bounds (fun s z => (H s z).1),
    average_subset_bound (laws n) T U hi hi' hφ prefixPeak prefixPeak_bounds (fun s z => (H s z).2)⟩

end Littlewood
