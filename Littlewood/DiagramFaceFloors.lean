module

public import Littlewood.DiagramFaceSupport

@[expose] public section

/-! Consequences of the exposed-face comparison prior to the three-model
classification in Proposition 4.13(b). -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology Classical
namespace Littlewood.Diagrams

@[fun_prop] theorem SignedFace.value_continuous (P : SignedFace) : Continuous P.value :=
  (P.poly.map (Int.castRingHom ℂ)).continuous.comp (fourier 1).continuous

theorem circle_geometricMean_nonneg (f : Torus → ℝ) : 0 ≤ geometricMean torusHaar f := by
  unfold geometricMean; split <;> positivity

/-- Specializing the auxiliary scale to zero retains the positive
remainder. The estimate holds for the actual supporting polynomials at every scale. -/
theorem FaceComparison.positive_floor {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    {T : ℝ} (ht : 0<T) :
    geometricMean torusHaar (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖)+
      geometricMean torusHaar (fun v => T/(T+(‖P.value v‖+‖Q.value v‖)^2)) ≤ G.regularizedMahler T := by
  let u (v : Torus) := T/(T+(‖P.value v‖+‖Q.value v‖)^2)
  have um : Measurable u := by dsimp [u]; fun_prop
  have weight : ∀ᵐ v ∂torusHaar, 0 ≤ u v ∧ u v<1 ∧ 0<T-u v*0 ∧
      u v*(T-u v*0+(‖P.value v‖+‖Q.value v‖)^2) ≤ T-u v*0 := by
    filter_upwards [P.ae_nonzero] with v pv
    have k := sq_pos_of_pos (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr pv) (norm_nonneg (Q.value v)))
    have d := add_pos ht k
    simp only [mul_zero,sub_zero,u]
    exact ⟨(div_pos ht d).le,(div_lt_one d).mpr (lt_add_of_pos_right _ k),ht,(div_mul_cancel₀ T d.ne').le⟩
  have h := comp ht (le_refl 0) u um weight
  simp only [mul_zero,sub_zero,H.regularizedMahler_zero] at h
  have boost := mul_le_mul_of_nonneg_left H.one_le_sqMahler (circle_geometricMean_nonneg u)
  exact (add_le_add_right (by simpa only [mul_one] using boost) _).trans h

theorem circle_geometricMean_mono {f g : Torus → ℝ} (good : finiteLog torusHaar g) (h : ∀ v, f v ≤ g v) :
    geometricMean torusHaar f ≤ geometricMean torusHaar g := by
  by_cases fg : finiteLog torusHaar f
  · rw [geometricMean,if_pos fg,geometricMean,if_pos good]
    exact exp_le_exp.mpr (integral_mono_ae fg.2 good.2 (fg.1.mono fun v hv => log_le_log hv (h v)))
  · rw [geometricMean,if_neg fg]; exact circle_geometricMean_nonneg _

/-- A positive constant below a continuous signal bounds its geometric mean. -/
theorem le_circle_mean {f : Torus → ℝ} (fc : Continuous f) {c : ℝ} (hc : 0<c)
    (bound : ∀ v, c ≤ f v) : c ≤ geometricMean torusHaar f := by
  have p (v) := hc.trans_le (bound v)
  have good : finiteLog torusHaar f := ⟨.of_forall p,(fc.log fun v => (p v).ne').integrable_of_hasCompactSupport
    (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩
  rw [← geometricMean_const (μ := torusHaar) c hc.le]
  exact circle_geometricMean_mono good bound

theorem FaceComparison.uniform_signal_floor {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    {c T : ℝ} (ht : 0<T) (hc : 0<c) (bound : ∀ v, c ≤ twoTerm T ‖P.value v‖ ‖Q.value v‖) :
    c ≤ G.regularizedMahler T := by
  have ct : Continuous (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖) := by dsimp [twoTerm]; fun_prop
  exact (le_circle_mean ct hc bound).trans ((le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (comp.positive_floor ht))

private theorem twoTerm_floor {T a b : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b)^2 ≤ twoTerm T a b := by
  have h : twoTerm 0 a b ≤ twoTerm T a b := by
    unfold twoTerm
    have l : (a+b)^2 ≤ T+(a+b)^2 := by linarith only [ht]
    have r : (a-b)^2 ≤ T+(a-b)^2 := by linarith only [ht]
    have e := mul_le_mul l r (sq_nonneg _) (add_nonneg ht (sq_nonneg _))
    simp only [zero_add]; linarith only [sqrt_le_sqrt e,ht]
  rwa [twoTerm_at_zero ha hb] at h

/-- A positive-scale two-term bound persists at zero squared scale. -/
theorem Diagram.mahler_floor_of_signals (G : Diagram) {f g : Torus → ℝ} (fc : Continuous f) (gc : Continuous g)
    (fp : ∀ v,0 ≤ f v) (gp : ∀ v,0 ≤ g v)
    (bound : ∀ {T : ℝ}, 0<T → geometricMean torusHaar (fun v => twoTerm T (f v) (g v)) ≤ G.regularizedMahler T) :
    geometricMean torusHaar (fun v => (max (f v) (g v))^2) ≤ G.sqMahler := by
  apply ge_of_tendsto G.regularizedMahler_tendsto
  filter_upwards [self_mem_nhdsWithin] with T ht
  change 0<T at ht
  let Y (v : Torus) := twoTerm T (f v) (g v)
  have pos (v : Torus) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have ct : Continuous Y := by dsimp [Y,twoTerm]; fun_prop
  have yg : finiteLog torusHaar Y := ⟨.of_forall pos,(ct.log fun v => (pos v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩
  exact (circle_geometricMean_mono yg (fun v => twoTerm_floor ht.le (fp v) (gp v))).trans (bound ht)

/-- The squared Mahler measure is at least the geometric mean of the
larger squared endpoint modulus. No limit of the endpoint polynomials is required. -/
theorem FaceComparison.mahler_floor {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q) :
    geometricMean torusHaar (fun v => (max ‖P.value v‖ ‖Q.value v‖)^2) ≤ G.sqMahler := by
  apply G.mahler_floor_of_signals P.value_continuous.norm Q.value_continuous.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  intro T ht
  exact (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (comp.positive_floor ht)

end Littlewood.Diagrams
