module

public import Littlewood.ResidueSpectrum
public import Littlewood.ResidueClusterScale

@[expose] public section

/-! Compare the grouped angular mean, including its frequency-separation
error, directly to the sum of the actual Fourier norms on the q arcs. -/
noncomputable section
open Real MeasureTheory Finset
namespace Littlewood

def gridMass (P : ProgressionSum) {q : ℕ} [NeZero q] (s : ℝ) :=
  (q:ℝ)⁻¹ * ∑ j : ZMod q, ‖progressionSpectrum P (gridArc j s)‖

theorem gridMass_continuous (P : ProgressionSum) {q : ℕ} [NeZero q] : Continuous (gridMass P (q := q)) :=
  continuous_const.mul (continuous_finsetSum _ (fun _ _ => (progressionSpectrum P).continuous.norm.comp
    (continuous_const.add ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const _)))))

def residueScaleCost (k : ℕ) := ((4*π+4+log 2)/log 2)*(2*k)

theorem residueScaleCost_nonneg (k : ℕ) : 0 ≤ residueScaleCost k := by
  have h := log_pos (by norm_num : (1:ℝ)<2); unfold residueScaleCost; positivity

theorem groupedMean_le_gridMass (P : ProgressionSum) {q : ℕ} [NeZero q] (hs : ∀ u ∈ P,u.progression.step=q)
    (r : EndIndex P → ℤ) (R : Finset ℤ) (y E : ℝ) (hy : 0 < y) (hE : 0<E) (small : E ≤ 1)
    (hyE : y ≤ E) (close : ∀ i,|(endpointRow P q i:ℝ)-r i| *y ≤ E^2)
    (hz : ∀ a ∉ R,residueMass (intervalJump P) r (endpointResidue P q) a=0) :
    groupedScaleMean R (residueMass (intervalJump P) r (endpointResidue P q)) (fun i => (i:ℝ)*y) (E^2)⁻¹ ≤
      (2*π*y/log 2)*(∫ s in (1:ℝ)..2,gridMass P (q := q) (s*y))+residueScaleCost P.length*E := by
  let z := residueMass (intervalJump P) r (endpointResidue P q)
  let W := (2*P.length:ℝ)
  let cost := (4+log 2)/log 2
  have hlog : 0<log 2 := log_pos (by norm_num)
  have Wn : 0 ≤ W := by dsimp [W]; positivity
  have cpos : 0 ≤ cost := by dsimp [cost]; positivity
  have diss : y*(∑ i, (|(r i:ℝ)-endpointRow P q i|+1)) ≤ 2*W*E := by
    rw [mul_sum]; apply (sum_le_sum (s := univ) (g := fun _ => 2*E) ?_).trans_eq
    · simp [EndIndex,Fintype.card_prod,W]; ring
    intro i _; have hh := close i
    rw [abs_sub_comm] at hh
    have hsq : E^2 ≤ E := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right small hE.le
    rw [mul_add,mul_one,mul_comm y]; exact (add_le_add (hh.trans hsq) hyE).trans_eq (by ring)
  let F (j : ZMod q) (s : ℝ) := ‖progressionSpectrum P (gridArc j (s*y))‖
  have Fc (j : ZMod q) : Continuous (F j) := (progressionSpectrum P).continuous.norm.comp
    (continuous_const.add ((AddCircle.continuous_mk' 1).comp ((continuous_id.mul continuous_const).div_const _)))
  have fine (j : ZMod q) :
      (∫ s in (1:ℝ)..2,‖waveSum R (fun i => residueDFT (z i) j) (fun i => (i:ℝ)*y) s‖/s)/log 2+
        cost*(∑ i ∈ R,‖residueDFT (z i) j‖)/sqrt (E^2)⁻¹ ≤
        (2*π*y/log 2)*(∫ s in (1:ℝ)..2,F j s)+residueScaleCost P.length*E := by
    let A (s : ℝ) := ‖waveSum R (fun i => residueDFT (z i) j) (fun i => (i:ℝ)*y) s‖
    have ac : Continuous A := (waveSum_continuous ..).norm
    have den (s : ℝ) (hs : s ∈ Set.uIcc 1 2) : s ≠ 0 := by rw [Set.uIcc_of_le (by norm_num)] at hs; exact (zero_lt_one.trans_le hs.1).ne'
    have pt (s : ℝ) (hs' : s ∈ Set.Icc 1 2) : A s/s ≤ 2*π*y*F j s+4*π*W*E := by
      have sp := zero_lt_one.trans_le hs'.1
      have eq : A s=‖waveSum R (fun i => residueDFT (z i) j) (fun i => (i:ℝ)) (s*y)‖ := by
        simp only [A,waveSum,mul_assoc,mul_comm y s]
      rw [eq]; apply (div_le_iff₀ sp).mpr
      apply (residue_spectrum_comparison P hs r R hz j (s*y)).trans
      have ch := wave_chord_le 0 (s*y)
      rw [wave_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg sp.le hy.le)] at ch
      rw [abs_of_nonneg (mul_nonneg sp.le hy.le)]
      have one := mul_le_mul_of_nonneg_right ch (norm_nonneg (progressionSpectrum P (gridArc j (s*y))))
      have two := mul_le_mul_of_nonneg_left diss (mul_nonneg (by positivity : 0 ≤ 2*π) sp.le)
      dsimp only [F]; linarith only [one,two]
    have inte := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ) ≤ 2)
      ((ac.continuousOn.div continuousOn_id den).intervalIntegrable)
      (((continuous_const.mul (Fc j)).add continuous_const).intervalIntegrable ..) pt
    change (∫ s in (1:ℝ)..2,A s/s) ≤ ∫ s in (1:ℝ)..2,2*π*y*F j s+4*π*W*E at inte
    rw [intervalIntegral.integral_add (f := fun s => 2*π*y*F j s) (g := fun _ => 4*π*W*E) ((continuous_const.mul (Fc j)).intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at inte
    norm_num only [show (2:ℝ)-1=1 by norm_num,one_smul] at inte
    have cW := mul_le_mul_of_nonneg_left (residueMass_weight P r R j) cpos
    rw [Real.sqrt_inv,Real.sqrt_sq hE.le,div_inv_eq_mul]
    apply (add_le_add (div_le_div_of_nonneg_right inte hlog.le) (mul_le_mul_of_nonneg_right cW hE.le)).trans_eq
    dsimp only [residueScaleCost,cost,W]; ring
  have np : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ => fine j)) (inv_nonneg.mpr (Nat.cast_nonneg q))).trans_eq
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  change _=(2*π*y/log 2)*(∫ s in (1:ℝ)..2,(q:ℝ)⁻¹*∑ j,F j s)+_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => (Fc j).intervalIntegrable ..),
    mul_add]
  field_simp [np,hlog.ne']

end Littlewood
