module

public import Littlewood.QuadraturePairing
public import Littlewood.QuadratureSlices

@[expose] public section

/-! Equation (4.11). Integrate the pointwise quartic quadrature in the
auxiliary circle variable, and evaluate its slices by the quadratic formula. -/
noncomputable section
open MeasureTheory Real Finset
namespace Littlewood.Diagrams.Quadrature

private def numerator (e b : Bool) (T : ℝ) (w y : ℂ) :=
  Dvalue e T (‖1-w‖^2)*(T+‖1-w+bCoeff e w*y‖^2)-correction e b*T

private theorem num_pos (e b : Bool) {T : ℝ} (hT : 1<T) (w y : ℂ) :
    0<numerator e b T w y := by
  let D := Dvalue e T (‖1-w‖^2)
  let g := correction e b
  have dg : g<D := by cases e <;> cases b <;> dsimp [g,D,Dvalue,correction,offset,slope] <;> linarith only [hT,sq_nonneg ‖1-w‖]
  have gp : 0 ≤ g := by cases e <;> cases b <;> norm_num [g,correction]
  change 0<D*(T+_)-g*T
  nlinarith only [mul_pos (zero_lt_one.trans hT) (sub_pos.mpr dg),mul_nonneg (gp.trans dg.le) (sq_nonneg ‖1-w+bCoeff e w*y‖)]

private theorem continuous_log_num (e b : Bool) {T : ℝ} (hT : 1<T) :
    Continuous (fun z : ℂ × ℂ => log (numerator e b T z.1 z.2)) := by
  have base : Continuous (fun z : ℂ × ℂ => numerator e b T z.1 z.2) := by
    cases e <;> unfold numerator Dvalue bCoeff <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact base.log fun z => (num_pos e b hT z.1 z.2).ne'

private theorem log_num_circle (e b : Bool) {T : ℝ} (hT : 1<T) {w : ℂ} (hw : ‖w‖=1) (y : ℂ) :
    log (numerator e b T w y)=log ‖(polyAt e b T y).eval w‖ := by
  rw [polynomial_on_circle _ _ _ _ _ hw,norm_mul,norm_pow,hw,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  change log (numerator e b T w y)=log |numerator e b T w y|
  rw [abs_of_pos (num_pos e b hT w y)]

private theorem sum_integral (l : Multiset ℂ) (f : ℂ → Torus → ℝ)
    (hi : ∀ w,Integrable (f w) torusHaar) :
    Integrable (fun y => (l.map fun w => f w y).sum) torusHaar ∧
    (∫ y,(l.map fun w => f w y).sum ∂torusHaar)=(l.map fun w => ∫ y,f w y ∂torusHaar).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact ⟨(hi a).add ih.1, (integral_add (hi a) ih.1).trans (congrArg _ ih.2)⟩

set_option maxHeartbeats 600000 in
theorem log_eight_node_quadrature (e b later : Bool) :
    let T := (time later)^2
    (∑ j : Fin 8,log (nodeValue e b T (chordNodeSq j)))/8 ≤
    (∫ x : Torus,log (nodeValue e b T (‖1-fourier 1 x‖^2)) ∂torusHaar)+log (1+(2/3:ℝ)^16)/4 := by
  intro T
  have hT : 1<T := time_sq_gt_one later
  let F (w : ℂ) (y : Torus) := log (numerator e b T w (fourier 1 y))
  let H (x y : Torus) := F (fourier 1 x) y
  let C := log (1+(2/3:ℝ)^16)/4
  have ch : Continuous (fun x : Torus => fourier 1 x) := (fourier 1).continuous
  have pair : Continuous (fun z : Torus × Torus => (fourier 1 z.1,fourier 1 z.2)) :=
    (ch.comp continuous_fst).prodMk (ch.comp continuous_snd)
  have compJoint := (continuous_log_num e b hT).comp (f := fun z : Torus × Torus => (fourier 1 z.1,fourier 1 z.2)) pair
  have joint : Continuous (Function.uncurry H) := compJoint
  have hj : Integrable (Function.uncurry H) (torusHaar.prod torusHaar) :=
    joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have slices (w : ℂ) : Integrable (F w) torusHaar := by
    have pair' : Continuous (fun y : Torus => (w,fourier 1 y)) := continuous_const.prodMk ch
    have compSlice := (continuous_log_num e b hT).comp (f := fun y : Torus => (w,fourier 1 y)) pair'
    have c : Continuous (F w) := compSlice
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨intg,ev⟩ := sum_integral quadraturePoints F slices
  have eval_slice (w : ℂ) (hw : ‖w‖=1) : (∫ y,F w y ∂torusHaar)=log (nodeValue e b T (‖1-w‖^2)) := by
    dsimp only [F]; simp_rw [log_num_circle e b hT hw]; exact slice_mean e b hT w hw
  have point (y : Torus) : (quadraturePoints.map fun w => F w y).sum/16 ≤ (∫ x,H x y ∂torusHaar)+C := by
    have eq : (quadraturePoints.map fun w => F w y)=(quadraturePoints.map fun w => log ‖(polyAt e b T (fourier 1 y)).eval w‖) := Multiset.map_congr rfl (fun w hw => log_num_circle e b hT (norm_at_node w hw) (fourier 1 y))
    rw [eq]; dsimp only [H,F]; simp_rw [log_num_circle e b hT (norm_character 1 _)]; exact test_quartic_quadrature e b later _ (norm_character ..)
  have hinner : Integrable (fun y => ∫ x,H x y ∂torusHaar) torusHaar := hj.integral_prod_right
  have cmp := integral_mono (intg.div_const 16) (hinner.add (integrable_const C)) point
  change (∫ y,(quadraturePoints.map fun w => F w y).sum/16 ∂torusHaar) ≤ (∫ y,(∫ x,H x y ∂torusHaar)+C ∂torusHaar) at cmp
  rw [integral_div,ev,Multiset.map_congr rfl (fun w hw => eval_slice w (norm_at_node w hw)),paired_node_sum (fun u => log (nodeValue e b T u)),
      integral_add hinner (integrable_const C),← integral_integral_swap (f := H) hj,integral_const] at cmp
  dsimp only [H] at cmp
  simp_rw [eval_slice _ (norm_character 1 _)] at cmp
  simp only [probReal_univ,one_smul] at cmp
  dsimp only [C] at cmp; linarith only [cmp]

end Littlewood.Diagrams.Quadrature
