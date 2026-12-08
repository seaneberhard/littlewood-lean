module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The pointwise logarithmic inequality behind (4.8), including the
positive quartic remainder. Distinct terms of the product account for the
two child layers and the correction needed in the tail estimate. -/
open Real
namespace Littlewood.Diagrams

private theorem log_product_split {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (parallelogram : u+v=2*(a+b)) :
    (log (1+4*a)+log (1+4*b))/2 + u/(1+u)*(v/(1+v)) ≤ log (1+u)+log (1+v) := by
  let H := 1+u+v
  let D := (1+u)*(1+v)
  have hp : 0<H := by dsimp [H]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have ap : 0<1+4*a := by positivity
  have bp : 0<1+4*b := by positivity
  have am : (1+4*a)*(1+4*b) ≤ H^2 := by
    have e : H=1+2*(a+b) := by dsimp [H]; linarith
    rw [e]; nlinarith [sq_nonneg (a-b)]
  have amlog := Real.log_le_log (mul_pos ap bp) am
  rw [log_mul ap.ne' bp.ne',log_pow] at amlog
  have rem := one_sub_inv_le_log_of_pos (div_pos dp hp)
  rw [log_div dp.ne' hp.ne',inv_div] at rem
  have frac : 1-H/D=u/(1+u)*(v/(1+v)) := by
    dsimp [H,D]; field_simp; ring
  rw [frac] at rem
  have dl : log D=log (1+u)+log (1+v) := log_mul (by positivity) (by positivity)
  rw [← dl]
  norm_num only [Nat.cast_ofNat] at amlog
  linarith only [amlog,rem]

/-- Apply the parallelogram identity to the pair with opposite odd parts.
The scale is squared here. -/
theorem paired_log (a b : ℂ) {T : ℝ} (hT : 0<T) :
    (log (1+4*(‖a‖^2/T))+log (1+4*(‖b‖^2/T)))/2 +
      ((‖a+b‖^2/T)/(1+‖a+b‖^2/T))*((‖a-b‖^2/T)/(1+‖a-b‖^2/T)) ≤
      log (1+‖a+b‖^2/T)+log (1+‖a-b‖^2/T) := by
  apply log_product_split <;> try positivity
  have e := parallelogram_law_with_norm ℂ a b
  field_simp; nlinarith only [e]

end Littlewood.Diagrams
