module

public import Littlewood.RandomPrefixes

@[expose] public section

/-! The little-o bounds in 3.12. Constants and the cutoff net are uniform
over the test functions and all the shifts already fixed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise InnerProductSpace
namespace Littlewood

private theorem separated_fibers (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J j : ℕ}
    (ht : ∀ n, 0 < t n) (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ n in atTop, ∀ m ≤ j, ∀ x,
      torusHaar.real (convFiber (P n).carrier (m • (Q n).carrier) x) ≤ γ/t n := by
  filter_upwards [dilate_separation P Q t (fun n => (ht n).le) hc
    (fun n => ⟨(P n).volume_pos,(Q n).volume_pos⟩) hcross 0 j γ hγ] with n hn
  intro m hm x
  have hsub : convFiber (P n).carrier (m • (Q n).carrier) x ⊆ convFiber (P n).carrier ((Q n).dilate j).carrier x := by
    rw [← ThickProgression.sumset_carrier_dilate]
    exact fun y hy => ⟨hy.1,(Q n).sumset_mono (by omega : m ≤ j+1) hy.2⟩
  apply (measureReal_mono hsub).trans
  rw [convFiber_progression,le_div_iff₀ (ht n),mul_comm]
  simpa [ThickProgression.dilate,ThickProgression.classSum] using (hn x).le

theorem different_class_mixed_decay (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J : ℕ}
    (ht : ∀ n, 0 < t n) (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) : ∀ᶠ n in atTop,
      ∀ f g : Torus → ℂ, MemLp f 2 torusHaar → MemLp g 2 torusHaar →
        Function.support f ⊆ (P n).carrier → Function.support g ⊆ (Q n).carrier →
        (∫ y, ‖f y‖^2 ∂torusHaar) ≤ A*t n → (∫ y, ‖g y‖^2 ∂torusHaar) ≤ A*t n →
        (∑' i : ℤ, ‖fourierCoeff f i‖^2*‖fourierCoeff g i‖^2) ≤ σ*t n := by
  filter_upwards [separated_fibers (j := 1) P Q t ht hc hcross (div_pos hσ (sq_pos_of_pos hA))] with n hn
  intro f g hf hg hs hv he₁ he₂
  have hδ := hn 1 le_rfl; simp only [one_nsmul] at hδ
  apply (mixed_fourier_overlap hf hg hs hv hδ).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul he₁ he₂ (integral_nonneg fun _ => sq_nonneg _) (mul_pos hA (ht n)).le)
    (div_nonneg (div_nonneg hσ.le (sq_nonneg A)) (ht n).le)).trans
  exact le_of_eq (by field_simp [hA.ne',(ht n).ne']; ring)

/-- For a sequence of the laws in 2.11, the conditional expected mixed
moment is o(t) and the expected squared supremum over half-lines is o(t²).
Both bounds are uniform over all admissible first and second vectors. -/
theorem same_class_correlation_decay (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J j : ℕ}
    (ht : ∀ n, 0 < t n) (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n ∧ m n ≤ j) (p : ℕ → PMF ℤ)
    (hp : ∀ n h, (p n h).toReal = waveWeight (m n • (Q n).carrier) h)
    {K A σ : ℝ} (hK : 0 < K) (hA : 0 < A) (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ (φ : Torus → ℂ) (hφ : MemLp φ 2 torusHaar) (v : SpectralVector),
      Function.support φ ⊆ (P n).carrier → (∀ y, ‖φ y‖ ≤ K*t n) →
      (∫ y, ‖φ y‖^2 ∂torusHaar) ≤ A*t n → ‖v‖^2 ≤ A*t n →
      (∫ h, ∑' i, ‖shiftedVector φ hφ h i‖^2*‖v i‖^2 ∂(p n).toMeasure) ≤ σ*t n ∧
      (∫ h, ⨆ c : ℤ, ‖⟪shiftedVector φ hφ h,cutVector v c⟫_ℂ‖^2 ∂(p n).toMeasure) ≤ σ*(t n)^2 := by
  let υ := σ/(4*A)
  have hυ : 0 < υ := div_pos hσ (by positivity)
  let D := 2*(A/υ+1)*K^2*A
  let C := K^2*(J+1:ℝ)*A
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let γ := min (σ/C) (σ/(2*D))
  have hγ : 0 < γ := lt_min (div_pos hσ hC) (div_pos hσ (by positivity))
  have hγC : γ*C ≤ σ := (le_div_iff₀ hC).mp (min_le_left ..)
  have hγD : γ*D ≤ σ/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp (min_le_right (σ/C) (σ/(2*D)))
    dsimp [γ]; linarith
  filter_upwards [separated_fibers (j := j) P Q t ht hc hcross hγ] with n hn
  intro φ hφ v hs hL he hv
  let T := t n
  have hT : 0 < T := ht n
  have hmn := (hm n).1
  have heq : m n • (Q n).carrier = ((Q n).dilate (m n-1)).carrier := by
    rw [← ThickProgression.sumset_carrier_dilate,show m n-1+1=m n by omega]
  obtain ⟨H₁,H₂⟩ := same_class_random_correlations (heq ▸ ((Q n).dilate (m n-1)).compact_carrier.measurableSet)
    (heq ▸ ((Q n).dilate (m n-1)).volume_pos) (p n) (hp n) hφ hs hL (hn _ (hm n).2) v (mul_pos hυ hT)
  have hvol : torusHaar.real (P n).carrier ≤ (J+1:ℝ)/T := (le_div_iff₀ hT).mpr
    (by rw [mul_comm]; linarith only [(hc n).1.2])
  have hβ : (γ/T)*(K*T)^2 = γ*K^2*T := by field_simp [hT.ne']; ring
  rw [hβ] at H₁ H₂
  constructor
  · apply H₁.trans
    calc
      _ ≤ (γ*K^2*T)*((J+1:ℝ)/T)*(A*T) := by gcongr
      _ = (γ*C)*T := by dsimp [C]; field_simp [hT.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hγC hT.le
  · apply H₂.trans
    have hf : (⌊‖v‖^2/(υ*T)⌋₊:ℝ) ≤ A/υ := by
      apply (Nat.floor_le (div_nonneg (sq_nonneg _) (mul_pos hυ hT).le)).trans
      apply (div_le_iff₀ (mul_pos hυ hT)).mpr
      convert hv using 1; dsimp [T]; field_simp [hυ.ne']; ring
    calc
      _ ≤ 2*(A/υ+1)*(γ*K^2*T*(A*T))+2*(A*T)*(υ*T) := by gcongr
      _ = (γ*D+2*A*υ)*T^2 := by dsimp [D]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hu : 2*A*υ = σ/2 := by dsimp [υ]; field_simp [hA.ne']; ring
        linarith

end Littlewood
