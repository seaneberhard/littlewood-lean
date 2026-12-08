module

public import Littlewood.MahlerAddition

@[expose] public section

/-! Multiplication by a factor with finite logarithm, constants and
quotients in the geometric means of Proposition 2.32. -/
noncomputable section
open MeasureTheory Real Filter
namespace Littlewood
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem geometricMean_congr {f g : Ω → ℝ} (eq : f =ᵐ[μ] g) : geometricMean μ f=geometricMean μ g := by
  classical
  have logs : (fun x => log (f x)) =ᵐ[μ] fun x => log (g x) := eq.mono fun _ h => congrArg log h
  have pos : (∀ᵐ x ∂μ,0<f x) ↔ ∀ᵐ x ∂μ,0<g x := eventually_congr (eq.mono fun _ h => by rw [h])
  have iff : finiteLog μ f ↔ finiteLog μ g := and_congr pos (integrable_congr logs)
  simp only [geometricMean,propext iff,integral_congr_ae logs]

theorem geometricMean_const (c : ℝ) (hc : 0 ≤ c) : geometricMean μ (fun _ : Ω => c)=c := by
  classical
  by_cases p : 0<c
  · have good : finiteLog μ (fun _ : Ω => c) := ⟨Eventually.of_forall fun _ => p,integrable_const _⟩
    simp [geometricMean,good,exp_log p]
  · obtain rfl : c=0 := le_antisymm (le_of_not_gt p) hc
    simp [geometricMean,finiteLog,NeZero.ne μ]

omit [IsProbabilityMeasure μ] in
theorem geometricMean_product {f g : Ω → ℝ} (good : finiteLog μ g) :
    geometricMean μ (f*g)=geometricMean μ f*geometricMean μ g := by
  classical
  have eq (pos : ∀ᵐ x ∂μ,0<f x) : (fun x => log ((f*g) x)) =ᵐ[μ] fun x => log (f x)+log (g x) := by
    filter_upwards [pos,good.1] with x px gx using log_mul px.ne' gx.ne'
  have iff : finiteLog μ (f*g) ↔ finiteLog μ f := by
    constructor
    · intro h
      have pos : ∀ᵐ x ∂μ,0<f x := by filter_upwards [h.1,good.1] with x hx gx using pos_of_mul_pos_left hx gx.le
      refine ⟨pos,((h.2.congr (eq pos)).sub good.2).congr ?_⟩
      exact Eventually.of_forall fun x => add_sub_cancel_right (log (f x)) (log (g x))
    · intro h
      exact ⟨(h.1.and good.1).mono fun _ hh => mul_pos hh.1 hh.2,(h.2.add good.2).congr (eq h.1).symm⟩
  by_cases hf : finiteLog μ f
  · rw [geometricMean,if_pos (iff.mpr hf),geometricMean,if_pos hf,geometricMean,if_pos good,integral_congr_ae (eq hf.1),
      integral_add hf.2 good.2,exp_add]
  · simp [geometricMean,hf,iff]

theorem geometricMean_scale {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    geometricMean μ (fun x => c*f x)=c*geometricMean μ f := by
  rcases eq_or_lt_of_le hc with z|pos
  · subst c; simp only [zero_mul,geometricMean_const 0 le_rfl]
  have good : finiteLog μ (fun _ : Ω => c) := ⟨Eventually.of_forall fun _ => pos,integrable_const _⟩
  have h := geometricMean_product (f := f) good
  rw [geometricMean_const c hc,mul_comm (geometricMean μ f) c] at h
  exact (geometricMean_congr (Eventually.of_forall fun x => mul_comm c (f x))).trans h

omit [IsProbabilityMeasure μ] in
theorem geometricMean_square {f : Ω → ℝ} (nn : ∀ᵐ x ∂μ,0 ≤ f x) :
    geometricMean μ (fun x => (f x)^2)=(geometricMean μ f)^2 := by
  classical
  have log2 (x) : log (f x^2)=2*log (f x) := by rw [log_pow]; norm_num
  have iff : finiteLog μ (fun x => (f x)^2) ↔ finiteLog μ f := by
    constructor
    · intro h
      have it := h.2
      simp_rw [log2] at it
      refine ⟨(h.1.and nn).mono (fun x ⟨px,hx⟩ => lt_of_le_of_ne hx (by intro e; simp [←e] at px)),(it.div_const 2).congr ?_⟩
      exact Eventually.of_forall fun x => by change 2*log (f x)/2=log (f x); ring
    · intro h; refine ⟨h.1.mono (fun x hx => pow_pos hx 2),?_⟩; simp_rw [log2]; exact h.2.const_mul 2
  by_cases hf : finiteLog μ f
  · rw [geometricMean,if_pos (iff.mpr hf),geometricMean,if_pos hf]; simp_rw [log2]; rw [integral_const_mul]
    exact exp_nat_mul _ 2
  · simp [geometricMean,hf,iff]

end Littlewood
