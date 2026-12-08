module

public import Littlewood.EndpointMean
public import Littlewood.SeparatedWaves

@[expose] public section

/-! The uniform improvement in (2.6) when at least three nonzero
residue vectors survive clustering. -/
noncomputable section
open Real MeasureTheory Finset
namespace Littlewood

private def clippedChord (x : Torus) := max ‖1-fourier (-1) x‖ 1

private theorem clippedChord_gap : 4/π < ∫ x,clippedChord x ∂torusHaar := by
  let g (x : Torus) := ‖1-fourier (-1) x‖
  have hg : Continuous g := (continuous_const.sub (fourier (T := (1:ℝ)) (-1)).continuous).norm
  have hf : Continuous clippedChord := hg.max continuous_const
  have hi (f : Torus → ℝ) (h : Continuous f) := h.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace f)
  have pos := integral_pos_of_integrable_nonneg_nonzero (x := (0:Torus)) (hf.sub hg) (hi _ (hf.sub hg))
    (show 0 ≤ fun x => clippedChord x-g x from fun x => sub_nonneg.mpr (le_max_left ..))
    (by simp [clippedChord,g])
  change 0 < ∫ x, clippedChord x - g x ∂torusHaar at pos
  rw [integral_sub (hi _ hf) (hi _ hg)] at pos
  change 0 < (∫ x,clippedChord x ∂torusHaar)-(∫ x : Torus, ‖1-fourier (-1) x‖ ∂torusHaar) at pos
  rwa [mean_unit_chord,sub_pos] at pos

theorem cyclic_three_endpoint_gap :
    ∃ δ : ℝ, 0<δ ∧ ∀ (N : ℕ) [NeZero N] (a b c : ZMod N → ℤ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 →
      4/π+δ ≤ (N:ℝ)⁻¹*∑ j : ZMod N,∫ x : Torus,
        endpointEnvelope (ZMod.dft (fun n => (a n:ℂ)) j)
          (ZMod.dft (fun n => (b n:ℂ)) j) ‖ZMod.dft (fun n => (c n:ℂ)) j‖ x ∂torusHaar := by
  refine ⟨(∫ x,clippedChord x ∂torusHaar)-4/π,sub_pos.mpr clippedChord_gap,?_⟩
  intro N inst a b c ha hb hc
  let A := ZMod.dft (fun n => (a n:ℂ))
  let B := ZMod.dft (fun n => (b n:ℂ))
  let C := ZMod.dft (fun n => (c n:ℂ))
  let d (x : Torus) := ‖1-fourier (-1) x‖
  let E (j : ZMod N) (x : Torus) := max ( ((‖A j‖+‖B j‖)/2)*d x) ‖C j‖
  have cont (j : ZMod N) : Continuous (E j) :=
    (continuous_const.mul (continuous_const.sub (fourier (T := (1:ℝ)) (-1)).continuous).norm).max continuous_const
  have row (j : ZMod N) : (∫ x,E j x ∂torusHaar) ≤ ∫ x,endpointEnvelope (A j) (B j) ‖C j‖ x ∂torusHaar := by
    let a' := (starRingEnd ℂ) (A j)
    let b' := (starRingEnd ℂ) (B j)
    let G (x : Torus) := max ‖(‖a'‖:ℂ)-(‖b'‖:ℂ)*fourier (-1) x‖ ‖C j‖
    have ph := endpoint_phase_integral a' b' (fun u => max u ‖C j‖)
    have id (x : Torus) : ‖a'+b'*fourier (-1) x‖=‖A j+B j*fourier 1 x‖ := by
      change ‖(starRingEnd ℂ) (A j)+(starRingEnd ℂ) (B j)*fourier (-1) x‖=_
      rw [fourier_neg,← map_mul,← map_add,Complex.norm_conj]
    simp_rw [id] at ph
    change (∫ x,E j x ∂torusHaar) ≤ ∫ x,max ‖A j+B j*fourier 1 x‖ ‖C j‖ ∂torusHaar
    rw [ph]
    have cg : Continuous G := (continuous_const.sub (continuous_const.mul (fourier (T := (1:ℝ)) (-1)).continuous)).norm.max continuous_const
    apply integral_mono ((cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro x; apply max_le_max_right
    simpa only [a',b',Complex.norm_conj] using positive_endpoints _ _ (norm_nonneg (a' : ℂ)) (norm_nonneg (b' : ℂ)) (fourier (-1) x) (norm_character ..)
  let v := (N:ℝ)⁻¹
  have nv : 0 ≤ v := inv_nonneg.mpr (Nat.cast_nonneg _)
  have bound (p : ZMod N → ℤ) (hp : p ≠ 0) : 1 ≤ v*∑ j, ‖ZMod.dft (fun n => (p n:ℂ)) j‖ := by
    simpa only [cyclicNorm_eq] using one_le_cyclicNorm p hp
  have base (x : Torus) : clippedChord x ≤ v*∑ j,E j x := by
    apply max_le
    · have low := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun (j : ZMod N) _ =>
          (le_max_left (((‖A j‖+‖B j‖)/2)*d x) ‖C j‖))) nv
      have ha' : 1 ≤ v*∑ j,‖A j‖ := bound a ha
      have hb' : 1 ≤ v*∑ j,‖B j‖ := bound b hb
      apply le_trans _ low
      simp_rw [div_mul_eq_mul_div,← Finset.sum_div,← Finset.sum_mul,Finset.sum_add_distrib]
      change d x ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (add_le_add ha' hb') (norm_nonneg (1-fourier (-1) x))]
    · exact (bound c hc).trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ => le_max_right _ ‖C j‖)) nv)
  have ci : Continuous clippedChord := ((continuous_const.sub (fourier (T := (1:ℝ)) (-1)).continuous).norm).max continuous_const
  have si : Continuous (fun x => v*∑ j,E j x) := (continuous_const.mul (continuous_finsetSum univ (fun j _ => cont j)))
  have h := integral_mono (ci.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _))
    (si.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) base
  change _ ≤ ∫ x,v*∑ j,E j x ∂torusHaar at h
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => (cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h
  rw [add_comm (4/π),sub_add_cancel]; exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => row j)) nv)

end Littlewood
