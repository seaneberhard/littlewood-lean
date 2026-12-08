module

public import Littlewood.PartitionShifts
public import Littlewood.DifferenceCutoff

@[expose] public section

/-! The restricted squared mass of the damped residual and the
actual threshold crossing in Lemma 3.13. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Littlewood

/-- The bound holds on every finite frequency set, uniformly in shifts,
with the fourth moment of the undamped input. -/
theorem difference_window_fourth (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) (H : List ℤ) (X : Finset ℤ) :
    (∑ n ∈ X, ‖fourierCoeff (fun x => multiplier H x*f x) n‖^2) ≤
      (4:ℝ)^H.length*Real.sqrt (X.card*fourthMoment f) := by
  have hvec := vector_energy (fourierVector f hf)
  have hs (n : ℤ) : ‖fourierCoeff f n‖^2 ≤ ‖fourierVector f hf‖^2 := by
    simpa [fourierVector_apply] using partial_vector_energy (fourierVector f hf) {n}
  have sum4 : Summable (fun n : ℤ => ‖fourierCoeff f n‖^4) := by
    apply (hvec.summable.mul_left (‖fourierVector f hf‖^2)).of_nonneg_of_le (fun n => by positivity)
    intro n
    rw [fourierVector_apply,show ‖fourierCoeff f n‖^4 = ‖fourierCoeff f n‖^2 * ‖fourierCoeff f n‖^2 by ring]
    exact mul_le_mul_of_nonneg_right (hs n) (sq_nonneg _)
  simp_rw [coeff_differences H (hf.integrable (by norm_num))]
  induction H generalizing X with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    apply Real.le_sqrt_of_sq_le
    have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) X (fun _ => 1) (fun n => ‖fourierCoeff f n‖^2)
    simp only [one_mul,one_pow,sum_const_zero,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum4.sum_le_tsum X (fun _ _ => by positivity)) (by positivity))
  | cons a H ih =>
    let v := differences H (fourierCoeff f)
    let g : ℤ ↪ ℤ := ⟨fun n => n-a,fun _ _ h => sub_left_inj.mp h⟩
    have h₁ := ih X
    have h₂ := ih (X.map g)
    simp only [sum_map,card_map] at h₂
    have h (n : ℤ) : ‖v n-v (n-a)‖^2 ≤ 2*‖v n‖^2+2*‖v (n-a)‖^2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v n) (v (n-a))) 2,sq_nonneg (‖v n‖-‖v (n-a)‖)]
    apply (sum_le_sum (fun n (_ : n ∈ X) => h n)).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,List.length_cons,pow_succ]
    change (∑ n ∈ X, ‖v n‖^2) ≤ _ at h₁
    change (∑ n ∈ X, ‖v (n-a)‖^2) ≤ _ at h₂
    linarith only [h₁,h₂]

namespace ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

theorem remainder_on_window (hl : 0 < l) (ht : ∀ n, 0 < t n) :
    ∀ᶠ n in atTop, ∀ (H : List ℤ) (X : Finset ℤ), (X.card:ℝ) ≤ 2*t (D.σ n) →
      (∑ j ∈ X, ‖fourierCoeff (dampedRemainder (List.ofFn (D.Q n)) (D.Y n) H) j‖^2) ≤
        2*(4:ℝ)^H.length*t (D.σ n)/l^4 := by
  filter_upwards [D.fourth] with n hf H X hx
  let s := t (D.σ n)
  have hs : 0 < s := ht _
  let f := remainder (List.ofFn (D.Q n)) (D.Y n)
  have hL : MemLp f 2 torusHaar := (D.memLp n).indicator (covered_measurable _).compl.nullMeasurableSet
  apply (difference_window_fourth f hL H X).trans
  have hb : (X.card:ℝ)*fourthMoment f ≤ (2*s/l^4)^2 := by
    apply (mul_le_mul hx hf (tsum_nonneg fun _ => pow_nonneg (norm_nonneg _) 4) (by positivity : 0 ≤ 2*s)).trans
    change 2*s*(1/l^8*s) ≤ _
    calc
      _ = 2*(s/l^4)^2 := by ring
      _ ≤ 4*(s/l^4)^2 := by nlinarith only [sq_nonneg (s/l^4)]
      _ = _ := by ring
  have hh := (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ 2*s/l^4))
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  ring

end ReconstructionPartition
end Littlewood
