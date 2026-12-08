module

public import Littlewood.IntervalJumps
public import Littlewood.ClusterWaves
public import Littlewood.SurvivingJumps

@[expose] public section

/-! The local lower bound at every scale that resolves the integer support. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

def intervalScaleCost (k : ℕ) := 4/π+((4+log 2)/log 2+4*π)*(2*k)

theorem intervalScaleCost_pos (k : ℕ) : 0 < intervalScaleCost k := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold intervalScaleCost; positivity

theorem dyadicIntegral_mono_band {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ s ∈ Set.Icc 1 2, F s ≤ G s) : dyadicIntegral F ≤ dyadicIntegral G := by
  rw [dyadicIntegral_eq,dyadicIntegral_eq]
  have hpos (s : ℝ) (hs : s ∈ Set.uIcc 1 2) : 0 < s := by
    rw [Set.uIcc_of_le (by norm_num)] at hs; exact zero_lt_one.trans_le hs.1
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hF.continuousOn.div continuousOn_id (fun s hs => (hpos s hs).ne')).intervalIntegrable)
    ((hG.continuousOn.div continuousOn_id (fun s hs => (hpos s hs).ne')).intervalIntegrable)
  exact fun s hs => div_le_div_of_nonneg_right (h s hs) (zero_le_one.trans hs.1)

theorem interval_scale_lower (P : ProgressionSum) (hs : ∀ u ∈ P,u.progression.step=1)
    (k : ℕ) (hk : P.length ≤ k) {y : ℝ} (hy : 0 < y) (hsize : (2*k:ℝ)/y < (activeSupport P).card) :
    let H := univ.image (intervalEnd P)
    let E := clusterError (clusterScales H) y
    let F (s : ℝ) := ‖waveSum univ (fun i => (intervalJump P i:ℂ)) (fun i => (intervalEnd P i:ℝ)*y) s‖
    4/π ≤ dyadicIntegral F/log 2+intervalScaleCost k*E := by
  classical
  intro H E F
  let v := intervalJump P
  let f := intervalEnd P
  let W := ∑ i, ‖(v i:ℂ)‖
  let C := (4+log 2)/log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 < E := clusterError_pos H hy
  have hF : Continuous F := (waveSum_continuous ..).norm
  have hW : W ≤ 2*(k:ℝ) := (intervalJump_weight P).le.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hk)
  by_cases small : E ≤ 1
  · have hG : 1 ≤ (E^2)⁻¹ := one_le_inv_iff₀.mpr ⟨by positivity,by nlinarith only [mul_le_mul small small hE.le zero_le_one]⟩
    have hcard : (Fintype.card (EndIndex P):ℝ) ≤ 2*(k:ℝ) := by
      simp only [EndIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [show (P.length:ℝ) ≤ k from by exact_mod_cast hk]
    obtain ⟨r,R,l,u,hl,hu,hne,hrng,hz,hclose,hfar⟩ :=
      surviving_jumps v f (activeSupport P) (fun n hn => by rw [intervalJump_prefix P hs]; exact (mem_activeSupport ..).mp hn)
        (intervalJump_total P) hy ((div_le_div_of_nonneg_right hcard hy.le).trans_lt hsize)
    let z := jumpMass univ v r
    let G (s : ℝ) := ‖waveSum R (fun a => (z a:ℂ)) (fun a => (a:ℝ)*y) s‖
    have hGc : Continuous G := (waveSum_continuous ..).norm
    let B := ∑ a ∈ R, ‖(z a:ℂ)‖
    have hB : B ≤ W := cluster_weight_le v r R
    have sep := separated_frequency_average R (fun a => (z a:ℂ)) (fun a => (a:ℝ)*y) hl hu hne hG
      (fun j hj => ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (hrng j hj).1) hy.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast (hrng j hj).2.1) hy.le⟩)
      (fun i hi j hj ne => by simpa only [← sub_mul,abs_mul,abs_of_nonneg hy.le] using hfar i hi j hj ne)
    let M := R.sup' ⟨l,hl⟩ (fun i => if i=l ∨ i=u then 0 else ‖(z i:ℂ)‖)
    have root : sqrt (E^2)⁻¹=E⁻¹ := by rw [Real.sqrt_inv,Real.sqrt_sq hE.le]
    change (∫ x,endpointEnvelope (z l) (z u) M x ∂torusHaar)-C*B/sqrt (E^2)⁻¹ ≤ _ at sep
    rw [root,div_inv_eq_mul,← dyadicIntegral_eq] at sep
    have ends := endpoint_integer_mean (z l) (z u) (hrng l hl).2.2 (hrng u hu).2.2 M
    have dst (i) : |(f i:ℝ)-r i| *y ≤ E := (hclose i).trans (by nlinarith only [mul_le_mul_of_nonneg_left small hE.le])
    have cmp := dyadicIntegral_mono_band hGc (hF.add continuous_const) (cluster_wave_compare v f r R hz hy.le dst)
    change dyadicIntegral G ≤ dyadicIntegral (fun s => F s + 4*π*W*E) at cmp
    rw [dyadicIntegral_add_const F hF] at cmp
    change dyadicIntegral G ≤ dyadicIntegral F+4*π*W*E*log 2 at cmp
    have divided := div_le_div_of_nonneg_right cmp hlog.le
    rw [add_div,mul_div_cancel_right₀ _ hlog.ne'] at divided
    have bw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB.trans hW) hC) hE.le
    have drift := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 4*π)) hE.le
    change _ ≤ dyadicIntegral G/log 2 at sep
    change _ ≤ dyadicIntegral F/log 2+(4/π+(C+4*π)*(2*k))*E
    linarith only [ends,sep,divided,bw,drift,mul_nonneg (by positivity : 0 ≤ 4/π) hE.le]
  · have hF₀ : 0 ≤ dyadicIntegral F := by
      rw [dyadicIntegral_eq]; exact intervalIntegral.integral_nonneg (by norm_num) (fun s hs => div_nonneg (norm_nonneg _) (zero_le_one.trans hs.1))
    have hc : 4/π ≤ intervalScaleCost k := by unfold intervalScaleCost; exact le_add_of_nonneg_right (by positivity)
    have cE := mul_le_mul_of_nonneg_left (le_of_not_ge small) (intervalScaleCost_pos k).le
    linarith only [div_nonneg hF₀ hlog.le,hc,cE]

end Littlewood
