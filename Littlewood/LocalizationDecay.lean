module

public import Littlewood.HalfLineLocalization
public import Littlewood.SeparatedShifts
public import Littlewood.Concentration

@[expose] public section

/-! The uniform choice of the enlargement in (3.1), and applications to
separated classes and the damped remainder. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise InnerProductSpace
namespace Littlewood

/-- Choose the enlargement before the scale, the two functions and the
half-line. Local squared energy at most ηt costs √(Bη)t. -/
theorem localization_budget {A B K σ : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hσ : 0 < σ) :
    ∃ q : ℕ, 0 < q ∧ ∀ J : ℕ, ∃ T : ℝ, ∀ (P : ThickProgression) (t η F : ℝ), 0 < t → T ≤ t →
    t*torusHaar.real P.carrier ≤ J → 0 ≤ η → 0 ≤ F →
    ∀ (f g : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar),
    Function.support f ⊆ P.carrier → (∀ x, ‖f x‖ ≤ K*t) → (∀ x, ‖g x‖ ≤ K*t) →
    arcMass f univ ≤ A → arcEnergy f univ ≤ F*t → arcEnergy g univ ≤ B*t →
    arcEnergy g (q • P.carrier) ≤ η*t → ∀ m : ℤ,
      ‖⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ‖ ≤ (Real.sqrt (F*η)+σ)*t := by
  let ε := min (1/2:ℝ) (σ^2/(8*K*A*B))
  let Γ := max 2 (32*Real.pi*K*A/σ)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hΓ : 2 ≤ Γ := le_max_left ..
  have hΓpos : 0 < Γ := (by norm_num : (0:ℝ) < 2).trans_le hΓ
  have herr : 2*ε*K*A*B ≤ (σ/2)^2 := by
    have hh := (le_div_iff₀ (show 0 < 8*K*A*B by positivity)).mp (min_le_right (1/2:ℝ) (σ^2/(8*K*A*B)))
    dsimp [ε]; linarith only [hh]
  have htail : 16*Real.pi/Γ*K*A ≤ σ/2 := by
    have hh := (div_le_iff₀ hσ).mp (le_max_right (2:ℝ) (32*Real.pi*K*A/σ))
    rw [show 16*Real.pi/Γ*K*A = (16*Real.pi*K*A)/Γ by ring]
    apply (div_le_iff₀ hΓpos).mpr; dsimp [Γ]; linarith only [hh]
  refine ⟨localizationDilation ε Γ,by unfold localizationDilation; omega,?_⟩
  intro J
  refine ⟨J/ε,?_⟩
  intro P t η F ht hT hvol hη hF f g hf hg hs hfB hgB hm he₁ he₂ hl m
  have hsize : torusHaar.real P.carrier ≤ ε := by
    apply (mul_le_mul_iff_right₀ ht).mp; linarith only [hvol,(div_le_iff₀ hε).mp hT]
  have H := half_line_localization P hε (min_le_left ..) hΓ (mul_pos hK ht).le (mul_pos hK ht).le hsize hf hg hs hfB hgB m
  have pair {u v c d : ℝ} (hc : 0 ≤ c) (hu : u ≤ c*t) (hv : v ≤ d*t) :
      Real.sqrt u*Real.sqrt v ≤ Real.sqrt (c*d)*t := by
    apply (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    rw [← Real.sqrt_mul (mul_nonneg hc ht.le),show c*t*(d*t) = c*d*t^2 by ring,Real.sqrt_mul' _ (sq_nonneg t),Real.sqrt_sq ht.le]
  have h₁ := pair hF he₁ hl
  have ha : 2*ε*(K*t)*arcMass f univ ≤ (2*ε*K*A)*t := by
    calc
      _ ≤ 2*ε*(K*t)*A := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have h₂ := (pair (by positivity) ha he₂).trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt herr).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ σ/2))) ht.le)
  have h₃ : 16*Real.pi/Γ*(K*t)*arcMass f univ ≤ σ/2*t := by
    calc
      _ ≤ 16*Real.pi/Γ*(K*t)*A := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 16*Real.pi/Γ*K*A*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htail ht.le
  linarith only [H,h₁,h₂,h₃]

/-- The second estimate in Lemma 3.12 for two distinct volume classes.
The eventual choice is uniform in both functions and every cutoff. -/
theorem different_class_prefix_decay (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J : ℕ}
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    {A B K σ : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ (f g : Torus → ℂ) (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar),
      Function.support f ⊆ (P n).carrier → Function.support g ⊆ (Q n).carrier →
      (∀ x, ‖f x‖ ≤ K*t n) → (∀ x, ‖g x‖ ≤ K*t n) →
      arcMass f univ ≤ A → arcEnergy f univ ≤ B*t n → arcEnergy g univ ≤ B*t n →
      ∀ m : ℤ, ‖⟪prefixSpectrum f hf m,fourierVector g hg⟫_ℂ‖ ≤ σ*t n := by
  let η := (σ/2)^2/B
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨q,hq,h⟩ := localization_budget hA hB hK (half_pos hσ)
  obtain ⟨T,hT⟩ := h J
  have hsep := dilate_separation P Q t (fun n => (ht n).le) hc (fun n => ⟨(P n).volume_pos,(Q n).volume_pos⟩)
    hcross (q-1) 0 (η/K^2) (by positivity)
  filter_upwards [hsep,htop.eventually_ge_atTop T] with n hn htn
  intro f g hf hg hs hv hfb hgb hm he₁ he₂ m
  have ho : t n*torusHaar.real ((Q n).carrier ∩ (q • (P n).carrier)) ≤ η/K^2 := by
    have he : q • (P n).carrier = ((P n).dilate (q-1)).carrier := by
      conv_lhs => rw [show q = (q-1)+1 by omega]; rw [ThickProgression.sumset_carrier_dilate]
    rw [he,inter_comm]
    simpa [translateSet,ThickProgression.dilate,ThickProgression.classSum] using (hn 0).le
  have he := arcEnergy_le (Q n).compact_carrier.measurableSet hg hv hgb (I := q • (P n).carrier)
  have hlocal : arcEnergy g (q • (P n).carrier) ≤ η*t n := by
    apply he.trans
    have hh := (le_div_iff₀ (sq_pos_of_pos hK)).mp ho
    nlinarith only [mul_le_mul_of_nonneg_right hh (ht n).le]
  have H := hT (P n) (t n) η B (ht n) htn (hc n).1.2 hη.le hB.le f g hf hg hs hfb hgb hm he₁ he₂ hlocal m
  rwa [show B*η = (σ/2)^2 by dsimp [η]; field_simp; ring,Real.sqrt_sq (half_pos hσ).le,add_halves] at H

end Littlewood
