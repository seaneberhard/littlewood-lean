module

public import Littlewood.DirichletLower

@[expose] public section

/-! Finite translation averages for separated real frequencies in
Lemma 2.22. Averaging over a single interval of translates is enough
for the required square-root error. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

def wave (x : ℝ) : ℂ := fourier 1 (x:Torus)
theorem wave_continuous : Continuous wave := (fourier (T := (1:ℝ)) 1).continuous.comp (AddCircle.continuous_mk' 1)
@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖=1 := norm_character ..
theorem wave_add (x y : ℝ) : wave (x+y)=wave x*wave y := by
  simp only [wave,AddCircle.coe_add,fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
@[simp] theorem wave_zero : wave 0=1 := by simp [wave,fourier_eval_zero,AddCircle.coe_zero]
@[simp] theorem wave_one : wave 1=1 := by simp [wave,AddCircle.coe_period,fourier_eval_zero]
theorem wave_nat_mul (n : ℕ) (x : ℝ) : wave (n*x)=(wave x)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

def waveSum {ι : Type*} (S : Finset ι) (z : ι → ℂ) (f : ι → ℝ) (s : ℝ) := ∑ i ∈ S, z i*wave (f i*s)

theorem waveSum_continuous {ι : Type*} (S : Finset ι) (z : ι → ℂ) (f : ι → ℝ) :
    Continuous (waveSum S z f) := continuous_finsetSum _ (fun _ _ => continuous_const.mul
      (wave_continuous.comp (continuous_const.mul continuous_id)))

theorem waveSum_norm_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) (f : ι → ℝ) (s : ℝ) :
    ‖waveSum S z f s‖ ≤ ∑ i ∈ S, ‖z i‖ := by
  simpa only [waveSum,norm_mul,norm_wave,mul_one] using norm_sum_le S (fun i => z i*wave (f i*s))

theorem circle_frequency_distance {v δ : ℝ} (h : δ ≤ |v|) (h' : |v| ≤ 1-δ) :
    δ ≤ ‖(v:Torus)‖ := by
  by_cases hn : δ ≤ 0
  · exact hn.trans (norm_nonneg _)
  have pos (x : ℝ) (hlo : δ ≤ x) (hhi : x ≤ 1-δ) : δ ≤ ‖(x:Torus)‖ := by
    have hx : 0 ≤ x := le_trans (le_of_not_ge hn) hlo
    have hx1 : x ≤ 1 := by linarith
    by_cases half : x ≤ 1/2
    · have ha : |x| ≤ |(1:ℝ)|/2 := by simpa [abs_of_nonneg hx] using half
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr ha,abs_of_nonneg hx]
      exact hlo
    · have eq : (x:Torus)=((x-1:ℝ):Torus) := by simpa only [sub_add_cancel] using AddCircle.coe_add_period (1:ℝ) (x-1)
      have hab : |x-1| = 1-x := by rw [abs_of_nonpos (sub_nonpos.mpr hx1)]; ring
      have ha : |x-1| ≤ |(1:ℝ)|/2 := by rw [hab,abs_one]; linarith
      rw [eq,(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr ha,hab]
      linarith
  have hh := pos |v| h h'
  rcases le_total 0 v with hv|hv
  · simpa [abs_of_nonneg hv] using hh
  · simpa [abs_of_nonpos hv,AddCircle.coe_neg] using hh

private def transfer (L : ℕ) (v : ℝ) := (∑ j ∈ range L,(wave v)^j)/(L:ℂ)

private theorem transfer_one {L : ℕ} (hL : 0 < L) {v : ℝ} (h : wave v=1) : transfer L v=1 := by
  simp [transfer,h,(show (L:ℂ) ≠ 0 by exact_mod_cast hL.ne')]

private theorem transfer_small {L : ℕ} {v δ : ℝ} (hd : 0<δ) (h : δ ≤ ‖(v:Torus)‖) (hL : 0 < L) :
    ‖transfer L v‖ ≤ 1/(2*δ*L) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have M := dirichletMass_chord L (v:Torus)
  have hh := (fourier_chord_bounds (v:Torus)).1
  change 4*‖(v:Torus)‖ ≤ unitChord (v:Torus) at hh
  have hcap : unitChord (L • (v:Torus)) ≤ 2 := by simpa only [unitChord,norm_one,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier (-1) (L • (v:Torus)))
  have hsmall : dirichletMass L (v:Torus)*(2*δ) ≤ 1 := by
    nlinarith only [M,hcap,mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))).trans hh) (show 0 ≤ dirichletMass L (v:Torus) from norm_nonneg _)]
  rw [transfer,norm_div,Complex.norm_natCast]
  change dirichletMass L (v:Torus)/L ≤ _
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hsmall hp.le]

/-- Retain the terms that have the same phase under the translation
by 1/B. All remaining terms have torus distance at least δ from zero. -/
theorem filtered_block {ι : Type*} [DecidableEq ι] (S A : Finset ι) (z : ι → ℂ) (f : ι → ℝ)
    {L : ℕ} (hL : 0 < L) {B δ a : ℝ} (_hB : 0<B) (hd : 0<δ) (hAS : A ⊆ S)
    (hkeep : ∀ j ∈ A, wave ((f j-a)/B)=1)
    (hsep : ∀ j ∈ S\A, δ ≤ ‖(((f j-a)/B:ℝ):Torus)‖) (s : ℝ) :
    ‖∑ j ∈ A,z j*wave ((f j-a)*s)‖ ≤
      (∑ h ∈ range L,‖waveSum S z f (s+h/B)‖)/(L:ℝ)+(∑ j ∈ S,‖z j‖)/(2*δ*L) := by
  classical
  let v (j : ι) := (f j-a)/B
  let t (h : ℕ) := s+(h:ℝ)/B
  let c (j : ι) := z j*wave ((f j-a)*s)
  let b (j : ι) := c j*transfer L (v j)
  have normc (j) : ‖c j‖=‖z j‖ := by simp [c,norm_mul]
  have sample (h : ℕ) : waveSum S z f (t h)*wave (-a*t h)=∑ j ∈ S,c j*(wave (v j))^h := by
    rw [waveSum,sum_mul]
    apply sum_congr rfl; intro j _
    dsimp only [c]; rw [mul_assoc,← wave_add,← wave_nat_mul,mul_assoc,← wave_add]
    congr 2; dsimp [t,v]; ring
  have avg : (∑ j ∈ S,b j)=(∑ h ∈ range L,waveSum S z f (t h)*wave (-a*t h))/(L:ℂ) := by
    simp_rw [sample]; rw [sum_comm,sum_div]
    apply sum_congr rfl; intro j _; dsimp [b,transfer]; rw [← mul_sum]; ring
  have havg : ‖∑ j ∈ S,b j‖ ≤ (∑ h ∈ range L,‖waveSum S z f (t h)‖)/(L:ℝ) := by
    rw [avg,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (by simpa only [norm_mul,norm_wave,mul_one] using norm_sum_le (range L) (fun h => waveSum S z f (t h)*wave (-a*t h))) (Nat.cast_nonneg _)
  have rest : ‖∑ j ∈ S\A,b j‖ ≤ (∑ j ∈ S,‖z j‖)/(2*δ*L) := by
    apply (norm_sum_le _ _).trans
    have h := sum_le_sum (fun j (hj : j ∈ S\A) => (by dsimp only [b]; rw [norm_mul,normc]; exact mul_le_mul_of_nonneg_left (transfer_small hd (hsep j hj) hL) (norm_nonneg _) : ‖b j‖ ≤ ‖z j‖*(1/(2*δ*L))))
    rw [← sum_mul] at h
    apply h.trans
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => norm_nonneg (z j))) (by positivity)
  have kept : ∑ j ∈ A,b j = ∑ j ∈ A,c j := sum_congr rfl fun j hj => by simp only [b,transfer_one hL (hkeep j hj),mul_one,v]
  have eq : (∑ j ∈ A,c j)=(∑ j ∈ S,b j)-(∑ j ∈ S\A,b j) := by rw [← kept,← sum_sdiff hAS (f := b)]; abel
  change ‖∑ j ∈ A,c j‖ ≤ _
  rw [eq]; exact (norm_sub_le _ _).trans (add_le_add havg rest)

end Littlewood
