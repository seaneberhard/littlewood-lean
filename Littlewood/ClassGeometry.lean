module

public import Littlewood.Concentration

@[expose] public section

/-! The common subsequence in Lemma 3.8 and the Haar-measure Ruzsa triangle
inequality used to identify the classes in Lemmas 3.9–3.10. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology
namespace Littlewood

theorem class_volume_subsequence {ι : Type*} [Countable ι] (t : ℕ → ℝ) (Q : ℕ → ι → Set Torus) :
    ∃ (σ : ℕ → ℕ) (v : ι × ι → ENNReal), StrictMono σ ∧ ∀ i j,
      Tendsto (fun n => ENNReal.ofReal (t (σ n))*torusHaar (Q (σ n) i + Q (σ n) j)) atTop (𝓝 (v (i,j))) := by
  let a (n : ℕ) (p : ι × ι) := ENNReal.ofReal (t n)*torusHaar (Q n p.1+Q n p.2)
  obtain ⟨v,σ,hσ,h⟩ := CompactSpace.tendsto_subseq a
  exact ⟨σ,v,hσ,fun i j => (tendsto_pi_nhds.mp h) (i,j)⟩

private theorem compact_sub {A B : Set Torus} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (A-B) := by
  change IsCompact (image2 (·-·) A B); rw [← image_prod]
  exact (hA.prod hB).image (continuous_fst.sub continuous_snd)

/-- Ruzsa's triangle inequality for compact sets on the normalized torus. -/
theorem torus_ruzsa_triangle {U V W : Set Torus} (hU : IsCompact U) (hV : IsCompact V) (hW : IsCompact W) :
    torusHaar.real (U-V)*torusHaar.real W ≤ torusHaar.real (U-W)*torusHaar.real (W-V) := by
  let A := U-W
  let B := W-V
  let oneS (S : Set Torus) := S.indicator (fun _ => (1:ℝ))
  let conv := convolution (oneS A) (oneS B) (ContinuousLinearMap.mul ℝ ℝ) torusHaar
  have hi {S : Set Torus} (h : IsCompact S) : Integrable (oneS S) torusHaar := (integrable_const _).indicator h.measurableSet
  have val {S : Set Torus} (h : IsCompact S) : (∫ x, oneS S x ∂torusHaar) = torusHaar.real S := by
    simp [oneS,integral_indicator_const _ h.measurableSet]
  have nonneg (S : Set Torus) (x : Torus) : 0 ≤ oneS S x := by by_cases h : x ∈ S <;> simp [oneS,h]
  have bound (x : Torus) (hx : x ∈ U-V) : torusHaar.real W ≤ conv x := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
    have fbound (y : Torus) : oneS W (u-y) ≤ oneS A y*oneS B (u-v-y) := by
      by_cases h : u-y ∈ W
      · have ha : y ∈ A := mem_sub.mpr ⟨u,hu,u-y,h,sub_sub_cancel u y⟩
        have hb : u-v-y ∈ B := mem_sub.mpr ⟨u-y,h,v,hv,sub_right_comm u y v⟩
        simp [oneS,h,ha,hb]
      · simpa [oneS,h] using mul_nonneg (nonneg A y) (nonneg B (u-v-y))
    have hci : Integrable (fun y => oneS A y*oneS B (u-v-y)) torusHaar := by
      apply (integrable_const (μ := torusHaar) (1:ℝ)).mono'
      · exact (((measurable_const.indicator (compact_sub hU hW).measurableSet).mul
          ((measurable_const.indicator (compact_sub hW hV).measurableSet).comp
            (measurable_const.sub measurable_id))) : Measurable _).aestronglyMeasurable
      · apply ae_of_all; intro y; by_cases ha : y ∈ A <;> by_cases hb : u-v-y ∈ B <;> simp [oneS,ha,hb]
    rw [← val hW,← integral_sub_left_eq_self (oneS W) torusHaar u]
    exact integral_mono_of_nonneg (ae_of_all _ fun y => nonneg W (u-y)) hci (ae_of_all _ fbound)
  have hiC := (hi (compact_sub hU hW)).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (hi (compact_sub hW hV))
  have hge := setIntegral_ge_of_const_le_real (compact_sub hU hV).measurableSet (measure_ne_top torusHaar _) bound hiC.integrableOn
  have hle : (∫ x in U-V, conv x ∂torusHaar) ≤ ∫ x, conv x ∂torusHaar := setIntegral_le_integral hiC (ae_of_all _ fun x => integral_nonneg (fun y => mul_nonneg (nonneg A y) (nonneg B (x-y))))
  calc
    _ = torusHaar.real W*torusHaar.real (U-V) := mul_comm _ _
    _ ≤ ∫ x, conv x ∂torusHaar := hge.trans hle
    _ = _ := by
      dsimp only [conv,A,B]
      rw [integral_convolution _ (hi (compact_sub hU hW)) (hi (compact_sub hW hV)),val (compact_sub hU hW),val (compact_sub hW hV)]; rfl

/-- Bounded rescaled differences are transitive if the middle set has
rescaled volume bounded away from zero. -/
theorem scaled_triangle_trans (t : ℕ → ℝ) (U V W : ℕ → Set Torus) {a b c : ℝ} (hc : 0 < c)
    (hcompact : ∀ n, IsCompact (U n) ∧ IsCompact (V n) ∧ IsCompact (W n))
    (ht : ∀ n, 0 ≤ t n) (hw : ∀ᶠ n in atTop, c ≤ t n*torusHaar.real (W n))
    (hu : ∀ᶠ n in atTop, t n*torusHaar.real (U n-W n) ≤ a)
    (hv : ∀ᶠ n in atTop, t n*torusHaar.real (W n-V n) ≤ b) :
    ∀ᶠ n in atTop, t n*torusHaar.real (U n-V n) ≤ a*b/c := by
  filter_upwards [hw,hu,hv] with n h₁ h₂ h₃
  have r := torus_ruzsa_triangle (hcompact n).1 (hcompact n).2.1 (hcompact n).2.2
  apply (le_div_iff₀ hc).mpr
  have g := mul_le_mul h₂ h₃ (mul_nonneg (ht n) measureReal_nonneg) ((mul_nonneg (ht n) measureReal_nonneg).trans h₂)
  nlinarith only [g,mul_le_mul_of_nonneg_left r (sq_nonneg (t n)),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (ht n) (measureReal_nonneg : 0 ≤ torusHaar.real (U n-V n)))]

end Littlewood
