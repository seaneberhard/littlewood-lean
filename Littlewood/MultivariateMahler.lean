module

public import Littlewood.PolynomialSlices
public import Littlewood.CharacterProjection
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-! Proposition 2.31(b) on finite-dimensional tori. A monomial shift
of an ordinary polynomial represents a Laurent polynomial, with unchanged
modulus on the torus. The several-variable bound uses successive leading
coefficients and Fubini's theorem, including logarithmic integrability. -/
noncomputable section
open MeasureTheory Filter Real Set Polynomial
namespace Littlewood

def circleEval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → Torus) :=
  MvPolynomial.eval (fun i => fourier 1 (x i)) p

private theorem circleEval_continuous {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Continuous (circleEval p) := by
  have cont : Continuous (fun x : Fin n → Torus => fun i => fourier 1 (x i)) :=
    continuous_pi fun i => (fourier 1).continuous.comp (continuous_apply i)
  exact p.continuous_eval.comp (f := fun x : Fin n → Torus => fun i => fourier 1 (x i)) cont

theorem multivariate_log_mean {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0)
    (hcoeff : ∀ m,p.coeff m ≠ 0 → 1 ≤ ‖p.coeff m‖) :
    (∀ᵐ x ∂productHaar (Fin n),circleEval p x ≠ 0) ∧
    Integrable (fun x => log ‖circleEval p x‖) (productHaar (Fin n)) ∧
    0 ≤ ∫ x,log ‖circleEval p x‖ ∂productHaar (Fin n) := by
  classical
  induction n with
  | zero =>
    have nz : p.coeff 0 ≠ 0 := fun h => hp (by rw [p.eq_C_of_isEmpty,h,map_zero])
    have ev (x) : circleEval p x=p.coeff 0 := by unfold circleEval; conv_lhs => rw [p.eq_C_of_isEmpty]; simp
    simp_rw [ev]; simp [nz,log_nonneg (hcoeff _ nz)]
  | succ n ih =>
    let P := MvPolynomial.finSuccEquiv ℂ n p
    let c := P.leadingCoeff
    have cp : c ≠ 0 := leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ n).injective).mpr hp)
    have cc (m) : c.coeff m=p.coeff (m.cons P.natDegree) :=
      MvPolynomial.finSuccEquiv_coeff_coeff m p P.natDegree
    obtain ⟨cn,ci,cm⟩ := ih c cp (fun m => by rw [cc]; exact hcoeff _)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Torus) 0
    have mp : MeasurePreserving E (productHaar (Fin (n+1))) (torusHaar.prod (productHaar (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ => torusHaar) 0
    let F (z : Torus × (Fin n → Torus)) := circleEval p (E.symm z)
    let Q (y : Fin n → Torus) := P.map (MvPolynomial.eval (fun i => fourier 1 (y i)))
    have eq (x : Torus) (y : Fin n → Torus) : F (x,y)=(Q y).eval (fourier 1 x) := by
      have phi : (fun i => fourier 1 (E.symm (x,y) i))=Fin.cons (fourier 1 x) (fun i => fourier 1 (y i)) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
      dsimp only [F,circleEval]; rw [phi]; exact MvPolynomial.eval_eq_eval_mv_eval' _ _ p
    have coeff : ∀ᵐ y ∂productHaar (Fin n),(Q y).leadingCoeff=circleEval c y ∧ circleEval c y ≠ 0 := by
      filter_upwards [cn] with y hy
      exact ⟨P.leadingCoeff_map_of_leadingCoeff_ne_zero _ hy,hy⟩
    have ct := circleEval_continuous p
    obtain ⟨M,hM⟩ := (isCompact_range ct).isBounded.exists_norm_le
    have cap (z) : ‖F z‖ ≤ max M 0 := (hM _ (mem_range_self (E.symm z))).trans (le_max_left ..)
    obtain ⟨nz,it,lb⟩ := polynomial_slices F Q (circleEval c) (ct.measurable.comp E.symm.measurable) (le_max_right M 0) cap eq coeff ci
    have pull : ∀ᵐ x ∂productHaar (Fin (n+1)),F (E x) ≠ 0 := mp.quasiMeasurePreserving.ae nz
    refine ⟨by simpa only [F,MeasurableEquiv.symm_apply_apply] using pull,?_,?_⟩
    · exact ((MeasurePreserving.symm E mp).integrable_comp_emb E.symm.measurableEmbedding).mp it
    · rw [← (MeasurePreserving.symm E mp).integral_comp' (fun x => log ‖circleEval p x‖)]; exact cm.trans lb

/-- Any monomial multiple of an integer polynomial, allowing an arbitrary
signed shift in every variable. This includes the ordinary polynomial at k=0. -/
theorem integer_laurent_mahler {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (hp : p ≠ 0) (k : Fin n → ℤ) :
    let P := MvPolynomial.map (Int.castRingHom ℂ) p
    let f (x : Fin n → Torus) := (∏ i,fourier (k i) (x i))*circleEval P x
    Integrable (fun x => log ‖f x‖) (productHaar (Fin n)) ∧ 1 ≤ exp (∫ x,log ‖f x‖ ∂productHaar (Fin n)) := by
  intro P f
  have nz : P ≠ 0 := by
    change MvPolynomial.map (Int.castRingHom ℂ) p ≠ 0
    rw [← (MvPolynomial.map (σ := Fin n) (Int.castRingHom ℂ)).map_zero]
    exact (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective).ne hp
  have cc (m) : P.coeff m ≠ 0 → 1 ≤ ‖P.coeff m‖ := by
    dsimp only [P]; rw [MvPolynomial.coeff_map]; change ((p.coeff m : ℤ):ℂ) ≠ 0 → 1 ≤ ‖((p.coeff m : ℤ):ℂ)‖
    intro h
    have v : p.coeff m ≠ 0 := by exact_mod_cast h
    rw [Complex.norm_intCast,← Int.cast_abs]; exact_mod_cast (Int.one_le_abs v)
  obtain ⟨_,it,lower⟩ := multivariate_log_mean P nz cc
  have norm_eq (x) : ‖f x‖=‖circleEval P x‖ := by
    dsimp only [f]; rw [norm_mul,norm_prod]; simp only [norm_character,Finset.prod_const_one,one_mul]
  simp_rw [norm_eq]; exact ⟨it,one_le_exp lower⟩

end Littlewood
