module

public import Littlewood.SingleLinkedWindow
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Proposition 2.28, the sharp L¹ norm of a single progression. -/
noncomputable section
open Finset MeasureTheory Real Set
namespace Littlewood

private theorem chord_comparison {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    2*π*x ≤ (1+2*π*x)*unitChord (x:Torus) := by
  have hl := (fourier_chord_bounds (x:Torus)).1
  have he : ‖(x:Torus)‖ = x := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr (by simpa [abs_of_nonneg hx] using hx'),abs_of_nonneg hx]
  rw [he] at hl
  change 4*x ≤ unitChord (x:Torus) at hl
  by_cases large : 1 ≤ π*x
  · have hx4 : 1 ≤ 4*x := large.trans (mul_le_mul_of_nonneg_right pi_lt_four.le hx)
    nlinarith [mul_le_mul_of_nonneg_left (hx4.trans hl) (by positivity : 0 ≤ 2*π*x)]
  have hsin : unitChord (x:Torus)=2*sin (π*x) := by
    have eq : fourier (-1) (x:Torus) = Complex.exp (-(↑(π*x):ℂ)*Complex.I + -(↑(π*x):ℂ)*Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; ring
    rw [unitChord,eq,chord_formula,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by simpa using mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith) pi_pos.le))]
  rcases hx.eq_or_lt with rfl|hxp
  · simp [unitChord]
  have hy := mul_pos pi_pos hxp
  have ht := (sin_gt_sub_cube hy (le_of_not_ge large)).le
  have cube : (π*x)^3 ≤ (π*x)^2 := by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge large) (sq_nonneg (π*x))]
  have factor := mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : 0 ≤ π*x^2)
  nlinarith only [ht,hsin,cube,factor,mul_le_mul_of_nonneg_left hl hy.le, mul_nonneg (mul_nonneg pi_pos.le hx) hx]

def scaledMass (N : ℕ) (s : ℝ) := dirichletMass N ((s/N:ℝ):Torus)/N

theorem scaled_cont (N : ℕ) : Continuous (scaledMass N) :=
  (((dirichletMass_continuous N).comp ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const (N:ℝ))))).div_const _

private theorem scaled_le_one (N : ℕ) (s : ℝ) : scaledMass N s ≤ 1 := by
  have h := norm_sum_le (range N) (fun j => (fourier 1 ((s/N:ℝ):Torus))^j)
  simp only [norm_pow,norm_character,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg N)).trans (div_self_le_one _)

private theorem scaled_cell_upper {N i : ℕ} (hN : 0 < N) (hi : 0 < i) (hmax : (i:ℝ)+1 ≤ N/2) :
    (∫ s in (i:ℝ)..i+1, scaledMass N s) ≤ (2/π^2)/(i:ℝ)+2/N := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have hip : (0:ℝ) < i := by exact_mod_cast hi
  let B := 2*π*(i:ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  have point (s : ℝ) (hs : s ∈ Icc (i:ℝ) (i+1)) : scaledMass N s ≤ unitChord (s:Torus)/B+2/N := by
    let x := s/N
    let y := (x:Torus)
    have hs₀ := hip.trans_le hs.1
    have hx : 0 < x := div_pos hs₀ hp
    have hxl : x ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [hs.2,hmax])
    have he : N • y = (s:Torus) := by rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (N:ℝ)*x=s by dsimp [x]; field_simp]
    have prod := dirichletMass_chord N y
    rw [he] at prod
    have h0 : 0 ≤ dirichletMass N y := norm_nonneg _
    have chord_le : unitChord (s:Torus) ≤ 2 := by simpa [unitChord,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier (-1) (s:Torus))
    have hh := mul_le_mul_of_nonneg_left (chord_comparison hx.le hxl) h0
    change _ ≤ dirichletMass N y*((1+2*π*x)*unitChord y) at hh
    rw [show dirichletMass N y*((1+2*π*x)*unitChord y) = (1+2*π*x)*(dirichletMass N y*unitChord y) by ring,prod] at hh
    have dpos : 0 < 2*π*x := by positivity
    have split : dirichletMass N y ≤ unitChord (s:Torus)/(2*π*x)+unitChord (s:Torus) := by
      apply (le_of_mul_le_mul_right (a := 2*π*x) _ dpos)
      rw [add_mul,div_mul_cancel₀ _ dpos.ne']; linarith only [hh]
    have hsi : B ≤ 2*π*s := mul_le_mul_of_nonneg_left hs.1 (by positivity)
    have den : 0 < 2*π*s := by positivity
    change dirichletMass N y/N ≤ _
    apply (div_le_div_of_nonneg_right (split.trans (add_le_add_right chord_le _)) hp.le).trans
    rw [add_div,div_div,show 2*π*x*(N:ℝ)=2*π*s by dsimp [x]; field_simp]
    exact add_le_add_left (div_le_div_of_nonneg_left (norm_nonneg _) hB hsi) _
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (i:ℝ) ≤ i+1)
    ((scaled_cont N).intervalIntegrable ..)
    ((((unitChord_continuous.comp (AddCircle.continuous_mk' (1:ℝ))).div_const B).add continuous_const).intervalIntegrable ..) point
  change _ ≤ ∫ s in (i:ℝ)..i+1, unitChord (s:Torus)/B+2/N at h
  rw [intervalIntegral.integral_add,intervalIntegral.integral_div,unitChord_cell,intervalIntegral.integral_const] at h
  · simp only [add_sub_cancel_left,one_smul] at h
    exact h.trans_eq (by dsimp [B]; ring)
  · exact ((unitChord_continuous.comp (AddCircle.continuous_mk' (1:ℝ))).div_const B).intervalIntegrable ..
  · exact intervalIntegrable_const

private theorem scaled_half_upper {N : ℕ} (hN : 0 < N) :
    (∫ s in (0:ℝ)..(N:ℝ)/2, scaledMass N s) ≤ (2/π^2)*(1+log N)+3 := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  let X := (N:ℝ)/2
  let k := ⌊X⌋₊
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have cells (i : ℕ) (hi : (i:ℝ) ≤ X) :
      (∫ s in (0:ℝ)..i, scaledMass N s) ≤ (2/π^2)*(harmonic (i-1):ℝ)+1+2*i/N := by
    induction i with
    | zero => simp
    | succ i ih =>
      by_cases hz : i=0
      · subst i
        have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one ((scaled_cont N).intervalIntegrable ..) intervalIntegrable_const
          (fun s _ => scaled_le_one N s)
        simp at h ⊢; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.le]
      have hi' : (i:ℝ)+1 ≤ X := by exact_mod_cast hi
      have hprev := ih (by linarith)
      have hcell := scaled_cell_upper hN (Nat.pos_of_ne_zero hz) hi'
      rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals ((scaled_cont N).intervalIntegrable 0 i) ((scaled_cont N).intervalIntegrable i _)]
      have hhar : (harmonic i:ℝ) = (harmonic (i-1):ℝ)+(i:ℝ)⁻¹ := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz; simp
      simp only [Nat.succ_sub_one,hhar]
      exact (add_le_add hprev hcell).trans_eq (by ring)
  have floor := (Nat.floor_le hx : (k:ℝ) ≤ X)
  have hlast := intervalIntegral.integral_mono_on (μ := volume) floor ((scaled_cont N).intervalIntegrable ..) intervalIntegrable_const
    (fun s _ => scaled_le_one N s)
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hlast
  have hh : (harmonic (k-1):ℝ) ≤ 1+log N := by
    have hn : k-1 ≤ N := by
      have hk : k ≤ N := by exact_mod_cast (floor.trans (by dsimp [X]; linarith : X ≤ (N:ℝ)))
      omega
    have hharm : harmonic (k-1) ≤ harmonic N := by
      simp only [harmonic]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => by positivity)
    exact (by exact_mod_cast hharm : (harmonic (k-1):ℝ) ≤ (harmonic N:ℝ)).trans (harmonic_le_one_add_log _)
  have hk2 : 2*(k:ℝ)/N ≤ 1 := (div_le_one hp).mpr (by dsimp [X] at floor; linarith)
  change (∫ s in (0:ℝ)..X, scaledMass N s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals ((scaled_cont N).intervalIntegrable 0 k) ((scaled_cont N).intervalIntegrable k X)]
  linarith only [cells k floor,hlast,Nat.lt_floor_add_one X,hk2,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/π^2)]

theorem mass_half (p : AP) :
    fourierL1 p.points = 2*∫ s in (0:ℝ)..(p.length:ℝ)/2, scaledMass p.length s := by
  let N := p.length
  let F (s : ℝ) := dirichletMass N (s:Torus)
  have hc : Continuous F := (dirichletMass_continuous N).comp (AddCircle.continuous_mk' (1:ℝ))
  have heven : (∫ x in (-1/2:ℝ)..0,F x)=∫ x in (0:ℝ)..1/2,F x := by
    simpa only [F,neg_zero,AddCircle.coe_neg,dirichletMass_even,neg_div] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) F).symm
  have hm : (volume : Measure Torus)=torusHaar := by simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  have hmap : Measure.map (fun x : Torus => p.step • x) torusHaar=torusHaar := by
    simpa only [natCast_zsmul] using (Measure.measurePreserving_zsmul torusHaar (show (p.step:ℤ) ≠ 0 by exact_mod_cast p.step_pos.ne')).map_eq
  rw [← mass_positiveSum]; simp_rw [norm_progression_dirichlet]
  change (∫ x, dirichletMass N (p.step • x) ∂torusHaar) = _
  rw [← integral_map (μ := torusHaar) (φ := fun x : Torus => p.step • x) (f := dirichletMass N) (continuous_id.nsmul p.step).aemeasurable (dirichletMass_continuous N).aestronglyMeasurable,hmap,← hm,← AddCircle.intervalIntegral_preimage 1 (-1/2),show (-1/2:ℝ)+1=1/2 by norm_num]
  change (∫ x in (-1/2:ℝ)..1/2,F x)=2*∫ s in (0:ℝ)..(N:ℝ)/2, scaledMass N s
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),heven,← two_mul]
  congr 1
  rcases eq_or_ne N 0 with h|h
  · simp [F,h,dirichletMass]
  · have hn : (N:ℝ) ≠ 0 := by exact_mod_cast h
    dsimp only [scaledMass]
    simp_rw [div_eq_inv_mul _ (N:ℝ)]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun x : ℝ => dirichletMass N (x:Torus)) (inv_ne_zero hn),inv_inv,smul_eq_mul,mul_zero,inv_mul_cancel_left₀ hn,show (N:ℝ)⁻¹*(N/2)=1/2 by field_simp]

/-- A uniform absolute bound in Proposition 2.28. -/
theorem progression_log_asymptotic (p : AP) (hp : 0 < p.length) :
    |fourierL1 p.points-sharpConstant*log p.length| ≤ sharpConstant*(1+log 2)+6 := by
  have hn : 0 ≤ log (p.length:ℝ) := log_nonneg (by exact_mod_cast hp)
  have low := progression_sharp_lower p
  rw [max_eq_right hn] at low
  have up := scaled_half_upper hp
  rw [← sub_nonneg] at up
  have eq := mass_half p
  have hc := sharpConstant_pos
  have ht : 0 ≤ sharpConstant*log 2 := mul_nonneg hc.le (log_nonneg (by norm_num))
  apply abs_le.mpr
  constructor
  · linarith
  · dsimp only [sharpConstant] at *
    simp only [div_eq_mul_inv] at eq up ht ⊢
    linarith only [eq,up,ht]

end Littlewood
