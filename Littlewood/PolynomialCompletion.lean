module

public import Littlewood.CompletionEigenvalue
public import Littlewood.MahlerAlgebra

@[expose] public section

/-! Proposition 2.32 with the denominators cleared on the circle.
The auxiliary polynomials have the degree and the four endpoint
coefficients required by the reflected matrix estimate. -/
noncomputable section
open Real Polynomial MeasureTheory Filter
open scoped ComplexConjugate
namespace Littlewood

def endpointPart (n : ℕ) (V W : ℂ[X]) :=
  C (V.eval 0)*W+C (V.coeff n)*conjugateReflect n W

private theorem reflect_degree_le {n : ℕ} {W : ℂ[X]} (hw : W.natDegree ≤ n) :
    (conjugateReflect n W).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [conjugateReflect,coeff_reflect,revAt_eq_self_of_lt hi,coeff_map,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hw hi),map_zero]

private theorem log_pos_integrable {f : Torus → ℝ} (cont : Continuous f) (nn : ∀ x,0 ≤ f x) :
    Integrable (fun x => max (log (f x)) 0) torusHaar := by
  apply Integrable.mono' (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((measurable_log.comp cont.measurable).max measurable_const).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]; exact max_le (log_le_self (nn x)) (nn x)

theorem cleared_endpoint_estimate {n : ℕ} (V W : ℂ[X]) (hv : V.natDegree ≤ n) (hw : W.natDegree<n)
    (w0 : W.eval 0=1) {T S u : ℝ} (snn : 0 ≤ S) (up : 0 ≤ u) (ul : u<1)
    (budget : u*(T-u*S+(‖V.eval 0‖+‖V.coeff n‖)^2) ≤ T-u*S) :
    let R := V-endpointPart n V W
    twoTerm (T-u*S) ‖V.eval 0‖ ‖V.coeff n‖+
      u*geometricMean torusHaar (fun x => S*polynomialSquare W x+polynomialSquare R x) ≤
      geometricMean torusHaar (fun x => T*polynomialSquare W x+polynomialSquare V x) := by
  intro R
  let z₀ := V.eval 0
  let z₁ := V.coeff n
  let H := 1-u
  have hp : 0<H := sub_pos.mpr ul
  let K := endpointPart n V W
  let W' := conjugateReflect n W
  obtain ⟨f⟩ := square_completion up ul budget
  let A := R+C ((H:ℂ)⁻¹)*K
  let B := C f.a*W+C f.b*W'
  have wn : W.coeff n=0 := coeff_eq_zero_of_natDegree_lt hw
  have w'0 : W'.eval 0=0 := by rw [conjugateReflect_zero,wn,map_zero]
  have w'n : W'.coeff n=1 := by dsimp only [W',conjugateReflect]; rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_map,coeff_zero_eq_eval_zero,w0,map_one]
  have kn : K.coeff n=z₁ := by dsimp only [K,endpointPart]; rw [coeff_add,coeff_C_mul,coeff_C_mul,wn,w'n]; ring
  have k0 : K.eval 0=z₀ := by dsimp only [K,endpointPart]; rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,w0,w'0]; ring
  have rn : R.coeff n=0 := by change (V-K).coeff n=0; rw [Polynomial.coeff_sub,kn]; exact sub_self _
  have r0 : R.eval 0=0 := by change (V-K).eval 0=0; rw [eval_sub,k0]; exact sub_self _
  have wd : W'.natDegree ≤ n := reflect_degree_le hw.le
  have kd : K.natDegree ≤ n := natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans hw.le) ((natDegree_C_mul_le ..).trans wd)
  have rd : R.natDegree ≤ n := (natDegree_sub_le ..).trans (max_le hv kd)
  have ad : A.natDegree ≤ n := natDegree_add_le_of_degree_le rd ((natDegree_C_mul_le ..).trans kd)
  have bd : B.natDegree ≤ n := natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans hw.le) ((natDegree_C_mul_le ..).trans wd)
  have a0 : A.eval 0=z₀/H := by dsimp only [A]; rw [eval_add,eval_mul,eval_C,r0,k0]; ring
  have an : A.coeff n=z₁/H := by dsimp only [A]; rw [coeff_add,coeff_C_mul,rn,kn]; ring
  have b0 : B.eval 0=f.a := by dsimp only [B]; rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,w0,w'0]; ring
  have bn : B.coeff n=f.b := by dsimp only [B]; rw [coeff_add,coeff_C_mul,coeff_C_mul,wn,w'n]; ring
  let L (x : Torus) := u*(S*polynomialSquare W x+polynomialSquare R x)
  let N (x : Torus) := H*(polynomialSquare A x+polynomialSquare B x)
  have eq : L+N=(fun x => T*polynomialSquare W x+polynomialSquare V x) := by
    funext x
    let w := fourier 1 x
    have ww : ‖W.eval w‖=‖W'.eval w‖ := by rw [conjugateReflect_eval hw.le (norm_character 1 x),norm_mul,norm_pow,norm_character,one_pow,one_mul,Complex.norm_conj]
    have kval : z₀*W.eval w+z₁*W'.eval w=K.eval w := by simp only [K,endpointPart,eval_add,eval_mul,eval_C,z₀,z₁,W']
    have reconstruct : R.eval w+K.eval w=V.eval w := by change (V-K).eval w+K.eval w=V.eval w; rw [eval_sub,sub_add_cancel]
    have ae : A.eval w=R.eval w+K.eval w/(H:ℂ) := by dsimp only [A]; rw [eval_add,eval_mul,eval_C]; ring
    have be : B.eval w=f.a*W.eval w+f.b*W'.eval w := by simp only [B,eval_add,eval_mul,eval_C]
    have h := f.identity ul (R.eval w) (W.eval w) (W'.eval w) ww
    dsimp only at h; rw [kval,reconstruct,← be] at h
    change u*(S*‖W.eval w‖^2+‖R.eval w‖^2)+H*(‖A.eval w‖^2+‖B.eval w‖^2)=T*‖W.eval w‖^2+‖V.eval w‖^2
    rw [ae]; exact h.symm
  have cont (p : ℂ[X]) : Continuous (polynomialSquare p) := ((p.continuous.comp (fourier 1).continuous).norm).pow 2
  have lc : Continuous L := continuous_const.mul ((continuous_const.mul (cont W)).add (cont R))
  have nc : Continuous N := continuous_const.mul ((cont A).add (cont B))
  have lp (x) : 0 ≤ L x := mul_nonneg up (add_nonneg (mul_nonneg snn (sq_nonneg _)) (sq_nonneg _))
  have np (x) : 0 ≤ N x := mul_nonneg hp.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := geometricMean_add lc.measurable nc.measurable (Eventually.of_forall lp) (Eventually.of_forall np)
    (log_pos_integrable lc lp) (log_pos_integrable nc np)
  rw [eq,show geometricMean torusHaar L=_ from geometricMean_scale up,show geometricMean torusHaar N=_ from geometricMean_scale hp.le] at h
  have m := reflected_root_bound A B ad bd
  dsimp only at m; rw [a0,an,b0,bn] at m
  have gain := mul_le_mul_of_nonneg_left m hp.le
  rw [f.endpoint ul] at gain
  exact (add_le_add_left gain _).trans ((add_comm ..).le.trans h)

end Littlewood
