module

public import Littlewood.LimitTorus

@[expose] public section

/-! The apparent singularity in the difference of two Dirichlet norms
does not obstruct weak convergence. The continuous upper and lower
approximations agree away from a shrinking neighborhood of b=0. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Littlewood

def normIncrement (a b c : ℂ) : ℝ := ‖a/b+c‖-‖a/b‖

private theorem increment_bound (a b c : ℂ) : |normIncrement a b c| ≤ ‖c‖ := by
  simpa only [normIncrement,add_sub_cancel_left] using abs_norm_sub_norm_le (a/b+c) (a/b)

private theorem regular_increment (a b c : ℂ) :
    ‖a+b*c‖-‖a‖=‖b‖*normIncrement a b c := by
  by_cases z : b=0
  · simp [z]
  have h : b*(a/b+c)=a+b*c := by field_simp
  have h' : b*(a/b)=a := by field_simp
  rw [← h,norm_mul,normIncrement,mul_sub,← norm_mul b (a/b),h']

def clippedIncrement (k : ℕ) (a b c : ℂ) : ℝ :=
  (‖a+b*c‖-‖a‖)/max (1/((k:ℝ)+1)) ‖b‖

def clipLoss (k : ℕ) (b : ℂ) : ℝ := 1-‖b‖/max (1/((k:ℝ)+1)) ‖b‖

private theorem clip_bounds (k : ℕ) (b : ℂ) : 0 ≤ clipLoss k b ∧ clipLoss k b ≤ 1 := by
  have p : 0 < max (1/((k:ℝ)+1)) ‖b‖ := (by positivity : 0 < 1/((k:ℝ)+1)).trans_le (le_max_left ..)
  exact ⟨sub_nonneg.mpr ((div_le_one p).mpr (le_max_right ..)),sub_le_self _ (div_nonneg (norm_nonneg _) p.le)⟩

private theorem clip_error (k : ℕ) (a b c : ℂ) :
    |normIncrement a b c-clippedIncrement k a b c| ≤ ‖c‖*clipLoss k b := by
  rw [clippedIncrement,regular_increment,show normIncrement a b c-‖b‖*normIncrement a b c/max (1/((k:ℝ)+1)) ‖b‖=
    normIncrement a b c*clipLoss k b by dsimp only [clipLoss]; ring,abs_mul,abs_of_nonneg (clip_bounds k b).1]
  exact mul_le_mul_of_nonneg_right (increment_bound ..) (clip_bounds k b).1

private theorem clip_eventually (b : ℂ) (nz : b ≠ 0) : ∀ᶠ k : ℕ in atTop,clipLoss k b=0 := by
  have p := norm_pos_iff.mpr nz
  obtain ⟨K,hK⟩ := exists_nat_ge (1/‖b‖)
  filter_upwards [eventually_ge_atTop K] with k hk
  have h : 1/‖b‖ ≤ (k:ℝ)+1 := by linarith only [hK,show (K:ℝ) ≤ k by exact_mod_cast hk]
  have small : 1/((k:ℝ)+1) ≤ ‖b‖ := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(div_le_iff₀ p).mp h,mul_comm ((k:ℝ)+1) ‖b‖])
  simp only [clipLoss,max_eq_right small,div_self p.ne',sub_self]

private theorem compare_integrals {X Ω : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (j : Ω → X) (hj : Continuous j) (a b c : C(X,ℂ)) (F G : C(X,ℝ))
    (gnn : ∀ x,0 ≤ G x) (gcap : ∀ x,G x ≤ ‖c‖)
    (err : ∀ x,|normIncrement (a x) (b x) (c x)-F x| ≤ G x) :
    |(∫ x,normIncrement (a (j x)) (b (j x)) (c (j x)) ∂m)-∫ x,F (j x) ∂m| ≤ ∫ x,G (j x) ∂m := by
  let H (x : X) := normIncrement (a x) (b x) (c x)
  let C := ‖c‖
  have meas : Measurable (fun x => H (j x)) := by
    have v := ((a.continuous.comp hj).measurable.div (b.continuous.comp hj).measurable)
    exact (v.add (c.continuous.comp hj).measurable).norm.sub v.norm
  have hi : Integrable (fun x => H (j x)) m := Integrable.mono' (integrable_const C) meas.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact (increment_bound ..).trans (c.norm_coe_le_norm _))
  have fi : Integrable (fun x => F (j x)) m := Integrable.mono' (integrable_const ‖F‖) (F.continuous.comp hj).aestronglyMeasurable
    (.of_forall fun x => F.norm_coe_le_norm _)
  rw [← integral_sub hi fi,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (Integrable.mono' (integrable_const C) (G.continuous.comp hj).aestronglyMeasurable
      (.of_forall fun x => by change ‖G (j x)‖ ≤ C; rw [Real.norm_eq_abs,abs_of_nonneg (gnn _)]; exact gcap _))
  exact .of_forall fun x => by change ‖H (j x)-F (j x)‖ ≤ G (j x); rw [Real.norm_eq_abs]; exact err _

/-- Passage to a bounded difference of norms with the pole of a
rational function. Only the limiting law must give the pole mass zero. -/
theorem normIncrement_weak_limit {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Y) [IsProbabilityMeasure μ] (ν : Measure Z) [IsProbabilityMeasure ν]
    (v : ℕ → Y → X) (u : Z → X) (hv : ∀ n,Continuous (v n)) (hu : Continuous u)
    (law : ∀ h : C(X,ℝ),Tendsto (fun n => ∫ x,h (v n x) ∂μ) atTop (𝓝 (∫ x,h (u x) ∂ν)))
    (a b c : C(X,ℂ)) (pole : ∀ᵐ x ∂ν,b (u x) ≠ 0) :
    Tendsto (fun n => ∫ x,normIncrement (a (v n x)) (b (v n x)) (c (v n x)) ∂μ) atTop
      (𝓝 (∫ x,normIncrement (a (u x)) (b (u x)) (c (u x)) ∂ν)) := by
  let C := ‖c‖
  let H (x : X) := normIncrement (a x) (b x) (c x)
  let F (k : ℕ) : C(X,ℝ) := ⟨fun x => clippedIncrement k (a x) (b x) (c x),by
    apply Continuous.div ((a.continuous.add (b.continuous.mul c.continuous)).norm.sub a.continuous.norm)
      (continuous_const.max b.continuous.norm)
    intro x; exact ((by positivity : 0 < 1/((k:ℝ)+1)).trans_le (le_max_left ..)).ne'⟩
  let G (k : ℕ) : C(X,ℝ) := ⟨fun x => C*clipLoss k (b x),by
    apply continuous_const.mul; apply continuous_const.sub
    apply b.continuous.norm.div (continuous_const.max b.continuous.norm)
    intro x; exact ((by positivity : 0 < 1/((k:ℝ)+1)).trans_le (le_max_left ..)).ne'⟩
  have err (k : ℕ) (x : X) : |H x-F k x| ≤ G k x := (clip_error ..).trans
    (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm x) (clip_bounds k _).1)
  have head (x : X) : |H x| ≤ C := (increment_bound ..).trans (c.norm_coe_le_norm x)
  have gnn (k : ℕ) (x : X) : 0 ≤ G k x := mul_nonneg (norm_nonneg _) (clip_bounds ..).1
  have gcap (k : ℕ) (x : X) : G k x ≤ C := mul_le_of_le_one_right (norm_nonneg _) (clip_bounds ..).2
  have gh (k : ℕ) : Integrable (fun x => G k (u x)) ν :=
    Integrable.mono' (integrable_const C) ((G k).continuous.comp hu).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (gnn ..)]; exact gcap ..)
  have zero : Tendsto (fun k => ∫ x,G k (u x) ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero Z ℝ (μ := ν)]
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (gh k).aestronglyMeasurable) (integrable_const C)
    · intro k; exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (gnn ..)]; exact gcap ..
    · filter_upwards [pole] with x nz
      apply tendsto_const_nhds.congr'
      exact (clip_eventually _ nz).mono fun k h => by change 0=C*clipLoss k _; rw [h,mul_zero]
  apply Metric.tendsto_nhds.mpr; intro ε hp
  obtain ⟨k,small⟩ := (zero.eventually_lt_const (by linarith : 0 < ε/4)).exists
  have gl := (law (G k)).eventually_lt_const (show (∫ x,G k (u x) ∂ν) < ε/3 by linarith)
  have fl := Metric.tendsto_nhds.mp (law (F k)) (ε/3) (by positivity)
  filter_upwards [gl,fl] with n gs fs
  have e := abs_le.mp (compare_integrals μ (v n) (hv n) a b c (F k) (G k) (gnn k) (gcap k) (err k))
  have h := abs_le.mp (compare_integrals ν u hu a b c (F k) (G k) (gnn k) (gcap k) (err k))
  rw [Real.dist_eq] at fs ⊢
  exact abs_lt.mpr ⟨by linarith only [e.1,h.2,(abs_lt.mp fs).1,gs,small,hp],
    by linarith only [e.2,h.1,(abs_lt.mp fs).2,gs,small,hp]⟩

end Littlewood
