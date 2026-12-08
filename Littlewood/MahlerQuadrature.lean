module

public import Littlewood.GeometricQuadrature
public import Littlewood.ChordMahler
public import Littlewood.TwoTermMahler

@[expose] public section

/-! The geometric-mean form of equation (4.11), with its normalization
by the exact circle mean d of the positive denominator D. -/
noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate
namespace Littlewood.Diagrams.Quadrature

def yValue (e b : Bool) (T u : ℝ) : ℝ :=
  largeRoot (T*(1-correction e b/Dvalue e T u)+u+secondSq e u) (u*secondSq e u)

theorem yValue_eq_twoTerm (e b : Bool) (T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    yValue e b T u=twoTerm (T*(1-correction e b/Dvalue e T u)) (√u) (√(secondSq e u)) := by
  have hv : 0 ≤ secondSq e u := by cases e <;> simp [secondSq,hu]
  rw [twoTerm_root,mul_pow,sq_sqrt hu,sq_sqrt hv]; rfl

private theorem denominator_pos (e : Bool) {T u : ℝ} (hT : 1<T) (hu : 0 ≤ u) :
    0<Dvalue e T u := by cases e <;> dsimp [Dvalue,offset,slope] <;> linarith

private theorem node_pos (e b : Bool) {T u : ℝ} (hT : 1<T) (hu : 0 ≤ u) :
    0<nodeValue e b T u := by
  let D := Dvalue e T u
  let g := correction e b
  have hd : 0<D := denominator_pos e hT hu
  have dg : g<D := by cases e <;> cases b <;> dsimp [g,D,Dvalue,offset,slope,correction] <;> linarith
  have v : 0 ≤ secondSq e u := by cases e <;> simp [secondSq,hu]
  change 0<(D*(T+u+secondSq e u)-g*T+√((D*(T+u+secondSq e u)-g*T)^2-4*(D^2*u*secondSq e u)))/2
  nlinarith only [mul_pos (zero_lt_one.trans hT) (sub_pos.mpr dg),mul_nonneg hd.le (add_nonneg hu v),
    sqrt_nonneg ((D*(T+u+secondSq e u)-g*T)^2-4*(D^2*u*secondSq e u))]

theorem log_mean_denominator (e : Bool) {T : ℝ} (hT : 1<T) :
    (∫ x : Torus,log (Dvalue e T (‖1-fourier 1 x‖^2)) ∂torusHaar)=log (dMean e T) := by
  have hp : 0<T+offset e := by cases e <;> dsimp [offset] <;> linarith
  have hq : 0 ≤ slope e := by cases e <;> norm_num [slope]
  exact log_mean_affine_chord hp hq

/-- Both choices b'=ℓ or 1 and g=0 or s², at both scales in (4.11). -/
theorem geometric_mean_quadrature (e b later : Bool) :
    let T := (time later)^2
    zeta e b T ≤ exp (∫ x : Torus,log (yValue e b T (‖1-fourier 1 x‖^2)) ∂torusHaar)/T := by
  intro T
  have hT : 1<T := time_sq_gt_one later
  have tp := zero_lt_one.trans hT
  let u (x : Torus) := ‖1-fourier 1 x‖^2
  have hu : Continuous u := ((continuous_const.sub (fourier 1).continuous).norm).pow 2
  have hd (x : Torus) : 0<Dvalue e T (u x) := denominator_pos e hT (sq_nonneg ‖1-fourier 1 x‖)
  have hn (x : Torus) : 0<nodeValue e b T (u x) := node_pos e b hT (sq_nonneg ‖1-fourier 1 x‖)
  have cf : Continuous (fun x => nodeValue e b T (u x)) := by
    cases e <;> dsimp [nodeValue,largeRoot,secondSq] <;> fun_prop
  have cd : Continuous (fun x => Dvalue e T (u x)) := by unfold Dvalue; fun_prop
  have dr := (cd.log fun x => (hd x).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have fr := (cf.log fun x => (hn x).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have quot (x) : yValue e b T (u x)=nodeValue e b T (u x)/Dvalue e T (u x) := by
    apply (eq_div_iff (hd x).ne').mpr
    rw [mul_comm]; exact (nodeValue_as_scaled_root e b tp (sq_nonneg _)).symm
  have integral_eq : (∫ x,log (yValue e b T (u x)) ∂torusHaar)=
      (∫ x,log (nodeValue e b T (u x)) ∂torusHaar)-log (dMean e T) := by
    simp_rw [quot,log_div (hn _).ne' (hd _).ne']
    rw [integral_sub fr dr,log_mean_denominator e hT]
  let V (j : Fin 8) := nodeValue e b T (chordNodeSq j)
  have vp (j) : 0<V j := node_pos e b hT (sq_nonneg _)
  have pp := Finset.prod_pos (s := univ) (fun j _ => vp j)
  have dp : 0<dMean e T := by
    dsimp only [dMean]; cases e <;> dsimp [offset,slope] <;> positivity
  have ip : 0 < inflation := by unfold inflation root4; positivity
  have rp : 0<root8 (∏ j,V j) := by dsimp [root8]; positivity
  have lr : log (root8 (∏ j,V j))=(∑ j,log (V j))/8 := by
    dsimp only [root8]; rw [log_sqrt (sqrt_nonneg _),log_sqrt (sqrt_nonneg _),log_sqrt pp.le,log_prod _ _ (fun j _ => (vp j).ne')]; ring
  have il : log inflation=log (1+(2/3:ℝ)^16)/4 := by
    dsimp only [inflation,root4]; rw [log_sqrt (sqrt_nonneg _),log_sqrt (by positivity)]; ring
  change root8 (∏ j,V j)/(T*dMean e T*inflation) ≤ exp (∫ x,log (yValue e b T (u x)) ∂torusHaar)/T
  apply (log_le_log_iff (div_pos rp (mul_pos (mul_pos tp dp) ip)) (div_pos (exp_pos _) tp)).mp
  rw [log_div rp.ne' (mul_pos (mul_pos tp dp) ip).ne',log_div (exp_pos _).ne' tp.ne',
    log_mul (mul_pos tp dp).ne' ip.ne',log_mul tp.ne' dp.ne',log_exp,integral_eq,lr,il]
  have h := log_eight_node_quadrature e b later
  change (∑ j,log (V j))/8 ≤ (∫ x,log (nodeValue e b T (u x)) ∂torusHaar)+_ at h
  linarith only [h]

end Littlewood.Diagrams.Quadrature
