module

public import Littlewood.EndpointMean
public import Littlewood.ProgressionOverlap
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Sharp lower mass for a Dirichlet kernel on a short arc. Integration
over each complete period of the numerator gives a harmonic sum. -/
noncomputable section
open Finset MeasureTheory Real Set
namespace Littlewood

def dirichletMass (N : ℕ) (x : Torus) := ‖∑ j ∈ range N, (fourier 1 x)^j‖

theorem dirichletMass_continuous (N : ℕ) : Continuous (dirichletMass N) :=
  (continuous_finsetSum _ (fun j _ => (fourier (T := (1:ℝ)) 1).continuous.pow j)).norm

def unitChord (x : Torus) := ‖1-fourier (-1) x‖

private theorem chord_pos_char (x : Torus) : unitChord x = ‖fourier 1 x-1‖ := by
  change ‖1-fourier (-1) x‖ = _
  rw [fourier_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,norm_sub_rev,map_one]
  
theorem unitChord_continuous : Continuous unitChord := (continuous_const.sub (fourier (T := (1:ℝ)) (-1)).continuous).norm

theorem dirichletMass_chord (N : ℕ) (x : Torus) : dirichletMass N x*unitChord x = unitChord (N • x) := by
  rw [chord_pos_char,chord_pos_char,dirichletMass,← norm_mul,geom_sum_mul]
  congr 2
  induction N with
  | zero => simp [fourier_eval_zero]
  | succ n ih => rw [pow_succ,ih,add_nsmul,one_nsmul]; simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem dirichletMass_even (N : ℕ) (x : Torus) : dirichletMass N (-x)=dirichletMass N x := by
  have he : fourier 1 (-x)=fourier (-1) x := by simp only [fourier_apply,one_zsmul,neg_one_zsmul]
  simp only [dirichletMass,he,fourier_neg,← map_pow,← map_sum,Complex.norm_conj]

theorem unitChord_cell (i : ℕ) : (∫ s in (i:ℝ)..i+1, unitChord (s:Torus))=4/π := by
  have hm : (volume : Measure Torus)=torusHaar := by simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [AddCircle.intervalIntegral_preimage,hm]
  exact mean_unit_chord

private theorem dirichlet_cell (N : ℕ) (hN : 0 < N) (i : ℕ) :
    (2/π^2)/((i:ℝ)+1) ≤ ∫ s in (i:ℝ)..i+1, dirichletMass N ((s/N:ℝ):Torus)/N := by
  let F (s : ℝ) := dirichletMass N ((s/N:ℝ):Torus)/N
  have hc : Continuous F := (((dirichletMass_continuous N).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const (N:ℝ))))).div_const _
  let B := 2*π*((i:ℝ)+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have point (s : ℝ) (hs : s ∈ Icc (i:ℝ) (i+1)) : unitChord (s:Torus) ≤ B*F s := by
    let y := ((s/N:ℝ):Torus)
    have hy : N • y = (s:Torus) := by rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (N:ℝ)*(s/N)=s by field_simp]
    have hnorm : ‖y‖ ≤ |s/N| := QuotientAddGroup.norm_mk_le_norm
    rw [abs_of_nonneg (div_nonneg ((Nat.cast_nonneg i).trans hs.1) hp.le)] at hnorm
    have h := (fourier_chord_bounds y).2
    change unitChord y ≤ _ at h
    have top := h.trans (mul_le_mul_of_nonneg_left (hnorm.trans (div_le_div_of_nonneg_right hs.2 hp.le)) (by positivity))
    rw [← hy,← dirichletMass_chord]
    have hb := mul_le_mul_of_nonneg_left top (show 0 ≤ dirichletMass N y from norm_nonneg _)
    exact hb.trans_eq (by dsimp only [B,F,y]; ring)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (i:ℝ) ≤ i+1)
    ((unitChord_continuous.comp (AddCircle.continuous_mk' (1:ℝ))).intervalIntegrable ..)
    ((continuous_const.mul hc).intervalIntegrable ..) point
  change (∫ s in (i:ℝ)..i+1, unitChord (s:Torus)) ≤ ∫ s in (i:ℝ)..i+1, B*F s at hh
  rw [unitChord_cell,intervalIntegral.integral_const_mul] at hh
  apply (le_of_mul_le_mul_left (a := B) _ hB)
  exact (by dsimp [B]; field_simp; ring : B*(2/π^2/((i:ℝ)+1))=4/π).le.trans hh

/-- The positive half of the arc suffices for half the sharp coefficient.
The bound holds for every radius and every positive length. -/
theorem dirichlet_half_arc (N : ℕ) (hN : 0 < N) {R : ℝ} (hR : 0 ≤ R) :
    (2/π^2)*log ((N:ℝ)*R) ≤ ∫ x in (0:ℝ)..R, dirichletMass N (x:Torus) := by
  let F (s : ℝ) := dirichletMass N ((s/N:ℝ):Torus)/N
  have hc : Continuous F := (((dirichletMass_continuous N).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const (N:ℝ))))).div_const _
  have bound (k : ℕ) : (2/π^2)*(harmonic k:ℝ) ≤ ∫ s in (0:ℝ)..k, F s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ,mul_add,
        ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 k) (hc.intervalIntegrable k _)]
      apply add_le_add ih
      simpa only [F,div_eq_mul_inv] using dirichlet_cell N hN k
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  let X := (N:ℝ)*R
  have hX : 0 ≤ X := mul_nonneg hp.le hR
  have hmono : (∫ s in (0:ℝ)..(⌊X⌋₊:ℝ), F s) ≤ ∫ s in (0:ℝ)..X, F s :=
    intervalIntegral.integral_mono_interval le_rfl (Nat.cast_nonneg _) (Nat.floor_le hX)
      (Filter.Eventually.of_forall fun s => div_nonneg (norm_nonneg _) hp.le) (hc.intervalIntegrable ..)
  have eq : (∫ s in (0:ℝ)..X, F s) = ∫ x in (0:ℝ)..R, dirichletMass N (x:Torus) := by
    dsimp only [F]
    simp_rw [div_eq_inv_mul _ (N:ℝ)]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun x : ℝ => dirichletMass N (x:Torus)) (inv_ne_zero hp.ne'),inv_inv,smul_eq_mul,mul_zero,inv_mul_cancel_left₀ hp.ne',show (N:ℝ)⁻¹*X=R from inv_mul_cancel_left₀ hp.ne' R]
  exact (mul_le_mul_of_nonneg_left (log_le_harmonic_floor X hX) (by positivity : 0 ≤ 2/π^2)).trans ((bound _).trans (hmono.trans_eq eq))

end Littlewood
