module

public import Littlewood.TorusRigidity
public import Littlewood.Progressions

@[expose] public section

/-! Fourier modulation, finite differences, and one-sided approximation in
Lemmas 3.4–3.5. The period is one and Haar measure is normalized. -/
noncomputable section
open MeasureTheory AddCircle Complex
namespace Littlewood

theorem norm_character (h : ℤ) (x : Torus) : ‖fourier h x‖ = 1 := Circle.norm_coe _

def difference {G : Type*} [Sub G] (h : ℤ) (b : ℤ → G) (n : ℤ) : G := b n - b (n-h)

def differences {G : Type*} [Sub G] : List ℤ → (ℤ → G) → ℤ → G
  | [], b => b
  | h::H, b => difference h (differences H b)

def multiplier : List ℤ → C(Torus,ℂ)
  | [] => 1
  | h::H => (1-fourier h)*multiplier H

theorem multiplier_bound (H : List ℤ) (x : Torus) : ‖multiplier H x‖ ≤ (2:ℝ)^H.length := by
  induction H with
  | nil => simp [multiplier]
  | cons h H ih =>
    change ‖(1-fourier h x)*multiplier H x‖ ≤ 2^(H.length+1)
    rw [norm_mul,pow_succ,mul_comm _ 2]
    apply mul_le_mul _ ih (norm_nonneg _) (by norm_num)
    simpa only [norm_one,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier h x)

private theorem char_integrable (h : ℤ) {f : Torus → ℂ} (hf : Integrable f torusHaar) :
    Integrable (fun x => fourier h x * f x) torusHaar :=
  hf.bdd_mul (fourier h).continuous.aestronglyMeasurable (ae_of_all _ fun x => (norm_character h x).le)

theorem coeff_modulate (f : Torus → ℂ) (h n : ℤ) :
    fourierCoeff (fun x => fourier h x * f x) n = fourierCoeff f (n-h) := by
  unfold fourierCoeff
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [smul_eq_mul,← mul_assoc,← fourier_add,neg_sub]
  rw [show -n+h=h-n by ring]

theorem coeff_sub {f g : Torus → ℂ} (hf : Integrable f torusHaar) (hg : Integrable g torusHaar) (n : ℤ) :
    fourierCoeff (fun x => f x-g x) n = fourierCoeff f n-fourierCoeff g n := by
  simp only [fourierCoeff,smul_eq_mul,mul_sub]
  exact integral_sub (char_integrable _ hf) (char_integrable _ hg)

theorem coeff_differences (H : List ℤ) {f : Torus → ℂ} (hf : Integrable f torusHaar) (n : ℤ) :
    fourierCoeff (fun x => multiplier H x * f x) n = differences H (fourierCoeff f) n := by
  induction H generalizing n with
  | nil => simp [multiplier,differences]
  | cons h H ih =>
    let g (x : Torus) := multiplier H x * f x
    have hg : Integrable g torusHaar := hf.bdd_mul (multiplier H).continuous.aestronglyMeasurable
      (ae_of_all _ (multiplier_bound H))
    have he : (fun x => multiplier (h::H) x*f x) = fun x => g x-fourier h x*g x := by
      funext x; change (1-fourier h x)*multiplier H x*f x = _; dsimp [g]; ring
    rw [he,coeff_sub hg (char_integrable h hg),coeff_modulate]
    change fourierCoeff _ n - fourierCoeff _ (n-h) = _
    rw [ih,ih]; rfl

private theorem coeff_congr {f g : Torus → ℂ} (h : f =ᵐ[torusHaar] g) (n : ℤ) :
    fourierCoeff f n = fourierCoeff g n :=
  integral_congr_ae (h.mono fun _ h => by simp [h])

theorem bessel_finite (X : Finset ℤ) {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) :
    ∑ n ∈ X, ‖fourierCoeff f n‖^2 ≤ ∫ x, ‖f x‖^2 ∂torusHaar := by
  let F := hf.toLp f
  have he (n : ℤ) : fourierCoeff (⇑F) n = fourierCoeff f n := coeff_congr hf.coeFn_toLp n
  have h := tsum_sq_fourierCoeff F
  have hsum := fourierBasis.orthonormal.inner_products_summable F
  simp_rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr] at hsum
  have hle := hsum.sum_le_tsum X (fun i _ => sq_nonneg _)
  simp only [he] at hle h
  refine hle.trans (h.trans ?_).le
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => by simp [F,hx])

theorem coeff_trigPoly_mul (S : Finset ℤ) (a : ℤ → ℂ) {u : Torus → ℂ}
    (hu : Integrable u torusHaar) (n : ℤ) :
    fourierCoeff (fun x => u x * trigPoly S a x) n = ∑ j ∈ S, a j*fourierCoeff u (n-j) := by
  have integrableTerm (j : ℤ) :
      Integrable (fun x : Torus => fourier (-n) x*(a j*(fourier j x*u x))) torusHaar :=
    char_integrable _ ((char_integrable _ hu).const_mul _)
  calc
    _ = ∫ x : Torus, ∑ j ∈ S, fourier (-n) x*(a j*(fourier j x*u x)) ∂torusHaar := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [smul_eq_mul,trigPoly_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j ∈ S, fourierCoeff (fun x => a j*(fourier j x*u x)) n := integral_finsetSum _ (fun j _ => integrableTerm j)
    _ = _ := by simp only [fourierCoeff.const_mul,coeff_modulate]

theorem coeff_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (trigPoly S a) n = if n ∈ S then a n else 0 := by
  let F := trigPoly S a
  have hm : ContinuousMap.toLp (E := ℂ) 2 torusHaar ℂ F = ∑ i ∈ S, a i • fourierLp 2 i := by
    unfold F trigPoly; rw [map_sum]; simp only [map_smul, fourierLp]
  have hc := fourierCoeff_toLp F n
  rw [← hc,← fourierBasis_repr, HilbertBasis.repr_apply_apply, hm, coe_fourierBasis]
  by_cases h : n ∈ S
  · rw [if_pos h]; exact orthonormal_fourier.inner_right_sum _ h
  · rw [if_neg h,inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : n ≠ j := fun e => h (e.symm ▸ hj)
    rw [inner_smul_right,orthonormal_fourier.inner_eq_zero hne,mul_zero]

end Littlewood
