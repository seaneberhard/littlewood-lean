module

public import Littlewood.GridTransference
public import Mathlib.Dynamics.Ergodic.AddCircle

@[expose] public section

/-! The two-frequency torus level set in Lemma 2.26. -/
noncomputable section
open MeasureTheory Finset Set
namespace Littlewood

private theorem closed_ball_length (x : Torus) {r : ℝ} (hr : 0 ≤ r) :
    torusHaar.real (Metric.closedBall x r) ≤ 2*r := by
  have hm : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [← hm,Measure.real,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (le_min zero_le_one (by positivity))]
  exact min_le_right .. 

/-- Translating a uniform rational grid through an arc of radius r hits
the arc at most (2r+1/q)q times. Centering the grid cells saves a factor
of two in the boundary term. -/
theorem shifted_grid_count (q : ℕ) [NeZero q] (u : Torus) {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter (fun j : ZMod q => ‖u+ZMod.toAddCircle j‖ < r)).card:ℝ)/(q:ℝ) ≤ 2*r+1/(q:ℝ) := by
  let W := univ.filter (fun j : ZMod q => ‖u+ZMod.toAddCircle j‖ < r)
  change (W.card:ℝ)/q ≤ _
  rw [← gridSet_volume q W]
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let δ := 1/(2*(q:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have inc : gridSet q W ⊆ Metric.closedBall (-u+(δ:Torus)) (r+δ) := by
    intro y hy
    have hw := (mem_filter.mp (show gridIndex q y ∈ W from hy)).2.le
    obtain ⟨v,hv,eq⟩ := gridIndex_remainder q y
    have hv' : |v-δ| ≤ δ := by
      apply abs_le.mpr; have hh : 1/(q:ℝ)=2*δ := by dsimp [δ]; ring
      constructor <;> linarith only [hv.1,hv.2,hh]
    have hdiff : ‖(v:Torus)-(δ:Torus)‖ ≤ δ := by
      rw [← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans hv'
    rw [Metric.mem_closedBall,dist_eq_norm]
    rw [show y-(-u+(δ:Torus)) = (u+ZMod.toAddCircle (gridIndex q y))+((v:Torus)-(δ:Torus)) by
      calc
        _ = (ZMod.toAddCircle (gridIndex q y)+(v:Torus))-(-u+(δ:Torus)) := congrArg (fun z => z-(-u+(δ:Torus))) eq
        _ = _ := by abel]
    exact (norm_add_le _ _).trans (add_le_add hw hdiff)
  apply (measureReal_mono inc).trans ((closed_ball_length _ (add_nonneg hr hδ.le)).trans_eq ?_)
  dsimp [δ]; ring

private theorem torus_nsmul_preserving {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (fun x : Torus => k • x) torusHaar torusHaar := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul torusHaar (show (k:ℤ) ≠ 0 by exact_mod_cast hk.ne')

def bohrBand (k : ℕ) (r : ℝ) := {x : Torus | ‖k • x‖ < r}

theorem bohrBand_measurable (k : ℕ) (r : ℝ) : MeasurableSet (bohrBand k r) :=
  measurableSet_lt (continuous_id.nsmul k).norm.measurable measurable_const

theorem bohrBand_mass {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) : torusHaar.real (bohrBand k r) ≤ 2*r := by
  have eq : bohrBand k r = (fun x : Torus => k • x) ⁻¹' Metric.ball 0 r := by ext x; simp [bohrBand,Metric.mem_ball,dist_zero_right]
  rw [eq,(torus_nsmul_preserving hk).measureReal_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact (measureReal_mono Metric.ball_subset_closedBall).trans (closed_ball_length _ hr)

/-- The closed frequency window in Lemma 2.25. -/
def frequencyWindow (q : ℕ) (t : ℝ) := {x : Torus | ‖q • x‖ ≤ 1/(2*t)}

theorem frequencyWindow_mass {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    torusHaar.real (frequencyWindow q t) ≤ 1/t := by
  have eq : frequencyWindow q t = (fun x : Torus => q • x) ⁻¹' Metric.closedBall 0 (1/(2*t)) := by
    ext x; simp [frequencyWindow,Metric.mem_closedBall,dist_zero_right]
  rw [eq,(torus_nsmul_preserving hq).measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact (closed_ball_length _ (by positivity)).trans_eq (by ring)

private theorem coprime_band_overlap {k q : ℕ} (hq : 0 < q) (hcop : k.Coprime q) {r : ℝ} (hr : 0 ≤ r) :
    torusHaar.real (bohrBand k r ∩ bohrBand q r) ≤ (2*r+1/(q:ℝ))*(2*r) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let D := bohrBand k r ∩ bohrBand q r
  let F := D.indicator (fun _ => (1:ℝ))
  let G := (bohrBand q r).indicator (fun _ => (1:ℝ))
  have hD : MeasurableSet D := (bohrBand_measurable k r).inter (bohrBand_measurable q r)
  let v := ZMod.unitOfCoprime k hcop
  let perm := v.mulLeft
  have shift (j : ZMod q) : k • ZMod.toAddCircle j = ZMod.toAddCircle (perm j) := by
    rw [← map_nsmul]; congr 1; change k • j = (v:ZMod q)*j; simp [v,nsmul_eq_mul]
  have zero (j : ZMod q) : q • ZMod.toAddCircle j = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  have point (x : Torus) : (∑ j : ZMod q, F (ZMod.toAddCircle j+x))/(q:ℝ) ≤ (2*r+1/(q:ℝ))*G x := by
    have a (j : ZMod q) : F (ZMod.toAddCircle j+x) =
        if x ∈ bohrBand q r ∧ ‖k • x + ZMod.toAddCircle (perm j)‖ < r then 1 else 0 := by
      simp only [F,D,Set.indicator,Set.mem_inter_iff,bohrBand,Set.mem_setOf_eq,smul_add,zero,zero_add,shift]
      simp only [add_comm (ZMod.toAddCircle (perm j)),and_comm]
    simp_rw [a]
    by_cases hx : x ∈ bohrBand q r
    · simp only [hx,true_and,G,Set.indicator_of_mem,mul_one]
      have re := Fintype.sum_equiv perm (fun j : ZMod q => if ‖k • x+ZMod.toAddCircle (perm j)‖ < r then (1:ℝ) else 0)
        (fun j => if ‖k • x+ZMod.toAddCircle j‖ < r then (1:ℝ) else 0) (fun _ => rfl)
      rw [re,Finset.sum_boole]
      exact shifted_grid_count _ _ hr
    · simp [hx,G]
  have iF : Integrable F torusHaar := (integrable_const (1:ℝ)).indicator hD
  have iG : Integrable G torusHaar := (integrable_const (1:ℝ)).indicator (bohrBand_measurable q r)
  have iT (j : ZMod q) : Integrable (fun x => F (ZMod.toAddCircle j+x)) torusHaar := ((measurePreserving_add_left torusHaar (ZMod.toAddCircle j)).integrable_comp iF.aestronglyMeasurable).mpr iF
  have bound := integral_mono ((integrable_finsetSum univ (fun j _ => iT j)).div_const (q:ℝ)) (iG.const_mul _) point
  rw [integral_div,integral_finsetSum _ (fun j _ => iT j),integral_const_mul] at bound
  simp only [integral_add_left_eq_self,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0)] at bound
  simp only [F,G,integral_indicator_const _ hD,integral_indicator_const _ (bohrBand_measurable q r),smul_eq_mul,mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (bohrBand_mass hq hr) (by positivity))

/-- The exact gcd coefficient in the two-grid superlevel estimate. -/
theorem bohr_band_overlap {k q : ℕ} (hk : 0 < k) (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) :
    torusHaar.real (bohrBand k r ∩ bohrBand q r) ≤ (2*r+(k.gcd q:ℝ)/q)*(2*r) := by
  let d := k.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have h₁ : k/d*d=k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have h₂ : q/d*d=q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hq' : 0 < q/d := Nat.pos_of_ne_zero (fun h => hq.ne' (by simpa [h] using h₂.symm))
  have eq : bohrBand k r ∩ bohrBand q r = (fun x : Torus => d • x) ⁻¹' (bohrBand (k/d) r ∩ bohrBand (q/d) r) := by
    ext x; simp only [bohrBand,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,← mul_smul,h₁,h₂]
  rw [eq,(torus_nsmul_preserving hd).measureReal_preimage ((bohrBand_measurable ..).inter (bohrBand_measurable ..)).nullMeasurableSet]
  have h := coprime_band_overlap hq' (Nat.coprime_div_gcd_div_gcd hd) hr
  have eqr : 1/((q/d:ℕ):ℝ)=(d:ℝ)/q := by
    apply (div_eq_div_iff (by exact_mod_cast hq'.ne') (by exact_mod_cast hq.ne')).mpr
    exact_mod_cast (show 1*q=d*(q/d) by rw [mul_comm d,h₂,one_mul])
  simpa only [eqr] using h

end Littlewood
