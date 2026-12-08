module

public import Littlewood.DiagramModelComparison

@[expose] public section

/-! The extra term from the first application of Proposition 4.13(a), at
a single scale. Superadditivity controls the denominator by the two-term mean. -/
noncomputable section
open Real MeasureTheory Filter
namespace Littlewood.Diagrams

private theorem positive_finite {f : Torus → ℝ} (fc : Continuous f) (fp : ∀ x,0<f x) :
    finiteLog torusHaar f :=
  ⟨.of_forall fp,(fc.log fun x => (fp x).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)⟩

private theorem square_mean {f : Torus → ℝ} (fp : ∀ v,0 ≤ f v) :
    geometricMean torusHaar (fun v => sqrt (f v))=sqrt (geometricMean torusHaar f) := by
  have e := geometricMean_square (μ := torusHaar) (f := fun v => sqrt (f v)) (Eventually.of_forall fun v => sqrt_nonneg _)
  simp_rw [sq_sqrt (fp _)] at e
  rw [e,sqrt_sq (circle_geometricMean_nonneg _)]

theorem ratio_circle_mean {D : Torus → ℝ} (dc : Continuous D) (dp : ∀ x,0<D x) {T : ℝ} (tp : 0<T) :
    geometricMean torusHaar (fun v => T/D v)=T/geometricMean torusHaar D := by
  let U (v : Torus) := T/D v
  have dg := positive_finite dc dp
  have dpos : 0<geometricMean torusHaar D := by rw [geometricMean,if_pos dg]; exact exp_pos _
  apply (eq_div_iff dpos.ne').mpr
  change geometricMean torusHaar U*geometricMean torusHaar D=T
  rw [← geometricMean_product dg,show U*D=(fun _ => T) by funext v; exact div_mul_cancel₀ _ (dp v).ne',geometricMean_const _ tp.le]

/-- If the two-term mean is small, the denominator of the extra term
has a uniform upper bound. This is the single-scale comparison behind (4.12). -/
private theorem denominator_bound {a b : Torus → ℝ} (ac : Continuous a) (bc : Continuous b)
    {t r : ℝ} (tp : 0<t) (rp : 1 ≤ r)
    (small : geometricMean torusHaar (fun v => twoTerm (t^2) (a v) (b v)) ≤ (r*t)^2) :
    geometricMean torusHaar (fun v => t^2+(a v+b v)^2) ≤ (2*r-1)^2*t^2 := by
  let D (v : Torus) := t^2+(a v+b v)^2
  let Y (v : Torus) := twoTerm (t^2) (a v) (b v)
  let h (v : Torus) := 2*sqrt (Y v)
  have yp (v) : 0<Y v := by dsimp [Y,twoTerm]; positivity
  have yc : Continuous Y := by dsimp [Y,twoTerm]; fun_prop
  have dc : Continuous D := by dsimp [D]; fun_prop
  have dp (v) : 0 ≤ D v := by dsimp [D]; positivity
  have hc : Continuous h := continuous_const.mul yc.sqrt
  have hg := positive_finite hc (fun v => mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr (yp v)))
  have cmp (v) : sqrt (D v)+t ≤ h v := by
    dsimp only [h,Y]; rw [twoTerm_sqrt_sum (sq_nonneg t)]
    have e : t ≤ sqrt (t^2+(a v-b v)^2) := le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (a v-b v)])
    dsimp only [D]; linarith only [e]
  have compare := circle_geometricMean_add_le (dc.sqrt.measurable) (g := fun _ => t) measurable_const
    (Eventually.of_forall fun _ => sqrt_nonneg _) (Eventually.of_forall fun _ => tp.le) hg (Eventually.of_forall cmp)
  change _ ≤ geometricMean torusHaar (fun v => 2*sqrt (Y v)) at compare
  rw [square_mean dp,geometricMean_const t tp.le,geometricMean_scale (by norm_num : (0:ℝ) ≤ 2),square_mean (fun v => (yp v).le)] at compare
  have nonneg : 0 ≤ r*t := mul_nonneg (by linarith only [rp]) tp.le
  have root := sqrt_le_sqrt small
  rw [sqrt_sq nonneg] at root
  change sqrt (geometricMean torusHaar Y) ≤ r*t at root
  have last : sqrt (geometricMean torusHaar D) ≤ (2*r-1)*t := by linarith only [compare,root]
  have square := pow_le_pow_left₀ (sqrt_nonneg _) last 2
  simpa only [sq_sqrt (circle_geometricMean_nonneg _),mul_pow] using square

/-- Bootstrap a lower bound for the normalized face mean at one scale
to a stronger lower bound for the original diagram at that scale. -/
theorem FaceComparison.improve_at_scale {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    {t U z c r : ℝ} (tp : 0<t) (upper : t^2 ≤ U) (rp : 1 ≤ r) (root : c ≤ r^2)
    (floor : z ≤ geometricMean torusHaar (fun v => twoTerm (t^2) ‖P.value v‖ ‖Q.value v‖)/t^2)
    (gain : c ≤ z+1/((2*r-1)^2*U)) : c ≤ exp (G.logLayer t) := by
  let D (v : Torus) := t^2+(‖P.value v‖+‖Q.value v‖)^2
  let Y (v : Torus) := twoTerm (t^2) ‖P.value v‖ ‖Q.value v‖
  have ts := sq_pos_of_pos tp
  have dc : Continuous D := by dsimp [D]; fun_prop
  have dp (v) : 0<D v := by dsimp [D]; positivity
  have dg := positive_finite dc dp
  have md : 0<geometricMean torusHaar D := by rw [geometricMean,if_pos dg]; exact exp_pos _
  have b := comp.positive_floor ts
  rw [G.regularizedMahler_sq tp,ratio_circle_mean dc dp ts] at b
  change geometricMean torusHaar Y+t^2/geometricMean torusHaar D ≤ t^2*exp (G.logLayer t) at b
  by_contra! sm
  have small : geometricMean torusHaar Y ≤ (r*t)^2 := by
    rw [mul_pow]
    have l := mul_le_mul_of_nonneg_right (sm.le.trans root) ts.le
    linarith only [b,l,div_pos ts md]
  have db := denominator_bound P.value_continuous.norm Q.value_continuous.norm tp rp small
  have up : geometricMean torusHaar D ≤ (2*r-1)^2*U := db.trans (mul_le_mul_of_nonneg_left upper (sq_nonneg _))
  have e := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) md up
  have lo := (le_div_iff₀ ts).mp floor
  have more : c ≤ z+1/geometricMean torusHaar D := gain.trans (add_le_add_right e _)
  have p := mul_le_mul_of_nonneg_right more ts.le
  rw [add_mul,div_mul_eq_mul_div,one_mul] at p
  linarith only [lo,p,b, mul_lt_mul_of_pos_right sm ts]

end Littlewood.Diagrams
