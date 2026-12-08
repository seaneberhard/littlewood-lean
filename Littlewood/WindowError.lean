module

public import Littlewood.Truncation

@[expose] public section

/-! Fourier error on a whole initial half-line for the exact exponential sum
in Lemma 3.5. The cutoff and multiplier are common to all lists of shifts. -/
noncomputable section
open MeasureTheory Set Real
namespace Littlewood

private theorem cmLp (F : C(Torus,ℂ)) : MemLp (⇑F) 2 torusHaar :=
  F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem square_split (x y z : ℂ) : ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖y-z‖^2) := by
  have h : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by simpa using norm_add_le (x-y) (y-z)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x-y‖-‖y-z‖)]

theorem truncation_window_error (A : Finset ℤ) (H : List ℤ) (X : Finset ℤ) (m : ℤ)
    (hX : ∀ n ∈ X, n ≤ m) (u : C(Torus,ℂ)) (hspec : ∀ n : ℤ, n < 0 → fourierCoeff u n = 0)
    (hu : ∀ x, ‖u x‖ ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∑ n ∈ X, ‖fourierCoeff (fun x => multiplier H x * truncatedSum A u c x) n -
      ((differences H (indicator A) n : ℤ):ℂ)‖^2 ≤
      2*((2^(H.length):ℝ)^2 * (2*c*(c*density A c)) +
        (prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m)^2 *
          ∫ x, ‖u x-1‖^2 ∂torusHaar) := by
  let S := diffFrequencies A H
  let b := differences H (indicator A)
  let a := positiveSum A
  let E := levelSet A c
  let M := multiplier H
  let K : ℝ := 2^H.length
  let F : C(Torus,ℂ) := M*(u*a)
  let G (x : Torus) := M x*truncatedSum A u c x
  have meas : MeasurableSet E := levelSet_measurable _ _
  have hG : G = E.indicator F := by
    funext x; by_cases hx : x ∈ E <;> simp [G,F,truncatedSum,E,a,hx,show (x ∈ levelSet A c) ↔ x ∈ E from Iff.rfl]
  have hD : (fun x => G x-F x) = Eᶜ.indicator (fun x => -F x) := by
    funext x; rw [hG]; by_cases hx : x ∈ E <;> simp [hx]
  have hGL : MemLp G 2 torusHaar := hG ▸ (cmLp F).indicator meas.nullMeasurableSet
  have hDL : MemLp (fun x => G x-F x) 2 torusHaar := hGL.sub (cmLp F)
  have hFbound (x : Torus) : ‖F x‖ ≤ K*‖a x‖ := by
    change ‖M x*(u x*a x)‖ ≤ _; rw [norm_mul,norm_mul]
    exact mul_le_mul (multiplier_bound H x) (by simpa using mul_le_mul_of_nonneg_right (hu x) (norm_nonneg (a x))) (by positivity) (by dsimp [K]; positivity)
  have hL := (cmLp a).integrable_norm_pow (p := 2) (by decide)
  have sublevel := sublevel_energy (μ := torusHaar) (⇑a) a.continuous.measurable hL hc
  have hset : Eᶜ = {x | ‖a x‖ < c} := by ext x; simp [E,levelSet,a]
  have hDint : (∫ x, ‖G x-F x‖^2 ∂torusHaar) ≤ K^2*(2*c*(c*density A c)) := by
    calc
      _ = ∫ x in Eᶜ, ‖F x‖^2 ∂torusHaar := by
        rw [← integral_indicator meas.compl]; apply integral_congr_ae; apply ae_of_all
        intro x; have eq := congrFun hD x
        by_cases hx : x ∈ Eᶜ <;> simp [eq,hx]
      _ ≤ ∫ x in Eᶜ, K^2*‖a x‖^2 ∂torusHaar := by
        apply setIntegral_mono_on ((cmLp F).integrable_norm_pow (p := 2) (by decide)).integrableOn
          ((hL.const_mul _).integrableOn) meas.compl
        intro x _; simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hFbound x) 2
      _ ≤ _ := by
        rw [integral_const_mul,hset]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [a,mass_circle] using sublevel
  have h₁ : (∑ n ∈ X, ‖fourierCoeff G n - fourierCoeff (⇑F) n‖^2) ≤ K^2*(2*c*(c*density A c)) := by
    have h := bessel_finite X hDL
    simp only [coeff_sub (hGL.integrable (by norm_num)) ((cmLp F).integrable (by norm_num))] at h
    exact h.trans hDint
  have h₂ := oneSided_error S X b m hX (cmLp u) hspec
  have heq : (fun x => u x*trigPoly S (fun i => (b i:ℂ)) x) = ⇑F := by
    funext x; rw [← positiveSum_differences A H x]; change _ = M x*(u x*a x); dsimp only [M,a]; ring
  have he (n : ℤ) : (if n ∈ S then (b n:ℂ) else 0) = (b n:ℂ) := by
    by_cases hn : n ∈ S <;> simp [hn,show n ∉ S → b n = 0 from fun h => diff_zero_outside A H h]
  simp only [heq,he] at h₂
  calc
    _ ≤ ∑ n ∈ X, 2*(‖fourierCoeff G n-fourierCoeff (⇑F) n‖^2+
      ‖fourierCoeff (⇑F) n-(b n:ℂ)‖^2) :=
        Finset.sum_le_sum fun n _ => square_split _ _ _
    _ ≤ _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]; linarith only [h₁,h₂]

/-- The squared Fourier error summed over all n ≤ m. -/
def halfLineError (Y : Torus → ℂ) (A : Finset ℤ) (H : List ℤ) (m : ℤ) : ℝ :=
  ∑' n : {i : ℤ // i ≤ m}, ‖fourierCoeff (fun x => multiplier H x*Y x) n.val -
    ((differences H (indicator A) n.val : ℤ):ℂ)‖^2

theorem halfLineError_bound (A : Finset ℤ) (H : List ℤ) (m : ℤ) (u : C(Torus,ℂ))
    (hspec : ∀ n : ℤ, n < 0 → fourierCoeff u n = 0) (hu : ∀ x, ‖u x‖ ≤ 1)
    {B c r t l : ℝ} (hB : 0 < B) (hc : 0 < c) (ht : 0 < t) (hl : 0 < l)
    (hlo : c ≤ t/l^2) (hhi : t*l^2 ≤ r) (hmass : c*density A c ≤ 7*B)
    (hdist : (∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ 9*B/r)
    (henergy : prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m ≤ 2*t) :
    halfLineError (truncatedSum A u c) A H m ≤ (28*(2^H.length:ℝ)^2+72)*B*t/l^2 := by
  let e (n : ℤ) := ‖fourierCoeff (fun x => multiplier H x*truncatedSum A u c x) n -
    ((differences H (indicator A) n : ℤ):ℂ)‖^2
  let K : ℝ := 2^H.length
  let D := prefixEnergy (diffFrequencies A H) (differences H (indicator A)) m
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 < r := (mul_pos ht (sq_pos_of_pos hl)).trans_le hhi
  have h₁ : K^2*(2*c*(c*density A c)) ≤ K^2*(14*B*(t/l^2)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    nlinarith only [mul_le_mul_of_nonneg_left hmass hc.le,mul_le_mul_of_nonneg_left hlo hB.le]
  have h₂ : D^2*(∫ x, ‖u x-1‖^2 ∂torusHaar) ≤ 36*B*(t/l^2) := by
    calc
      _ ≤ (2*t)^2*(9*B/(t*l^2)) := by
        apply mul_le_mul ((sq_le_sq₀ hD (by positivity)).mpr henergy)
          (hdist.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hhi))
          (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hfin (Z : Finset {i : ℤ // i ≤ m}) :
      ∑ i ∈ Z, e i.val ≤ (28*K^2+72)*B*t/l^2 := by
    let j := Function.Embedding.subtype (fun n : ℤ => n ≤ m)
    let X := Z.map j
    have hx (i) (hi : i ∈ X) : i ≤ m := by obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hi; exact n.property
    have he := truncation_window_error A H X m hx u hspec hu hc
    calc
      _ = ∑ i ∈ X, e i := (Finset.sum_map Z j e).symm
      _ ≤ _ := he.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  exact (summable_of_sum_le (fun _ => sq_nonneg _) hfin).tsum_le_of_sum_le hfin

end Littlewood
