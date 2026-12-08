module

public import Littlewood.EndpointMean

@[expose] public section

/-! The integration step of Lemma 2.22. A forward translation by u
costs at most twice u times the uniform bound before normalization. -/
noncomputable section
open Real MeasureTheory Set
namespace Littlewood

def dyadicWeight (s : ℝ) := (max 1 s)⁻¹
private theorem weight_cont : Continuous dyadicWeight := (continuous_const.max continuous_id).inv₀
  (fun x => (zero_lt_one.trans_le (le_max_left 1 x)).ne')
private theorem weight_nonneg (s : ℝ) : 0 ≤ dyadicWeight s := inv_nonneg.mpr (zero_le_one.trans (le_max_left ..))
private theorem weight_le_one (s : ℝ) : dyadicWeight s ≤ 1 := inv_le_one_of_one_le₀ (le_max_left ..)

def dyadicIntegral (f : ℝ → ℝ) := ∫ s in (1:ℝ)..2, f s * dyadicWeight s

theorem dyadicIntegral_eq (f : ℝ → ℝ) : dyadicIntegral f = ∫ s in (1:ℝ)..2, f s/s := by
  apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le (by norm_num)] at hs
  simp [dyadicWeight,max_eq_right hs.1,div_eq_mul_inv]

theorem dyadicIntegral_one : dyadicIntegral (fun _ => 1) = log 2 := by
  rw [dyadicIntegral_eq]; simp only [one_div]
  rw [integral_inv (by norm_num : (0:ℝ) ∉ uIcc 1 2),div_one]

theorem dyadicIntegral_const (a : ℝ) : dyadicIntegral (fun _ => a) = a*log 2 := by
  rw [← dyadicIntegral_one]; simp [dyadicIntegral,intervalIntegral.integral_const_mul]

theorem dyadicIntegral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, f s ≤ g s) : dyadicIntegral f ≤ dyadicIntegral g :=
  intervalIntegral.integral_mono_on (by norm_num) ((hf.mul weight_cont).intervalIntegrable ..)
    ((hg.mul weight_cont).intervalIntegrable ..) (fun s _ => mul_le_mul_of_nonneg_right (h s) (weight_nonneg s))

theorem dyadicIntegral_shift {f : ℝ → ℝ} (hf : Continuous f) {M u : ℝ} (hu : 0 ≤ u)
    (hn : ∀ s, 0 ≤ f s) (hb : ∀ s, f s ≤ M) :
    dyadicIntegral (fun s => f (s+u)) ≤ dyadicIntegral f+2*M*u := by
  let g (s : ℝ) := f s * dyadicWeight s
  have hg : Continuous g := hf.mul weight_cont
  have hnn (s : ℝ) : 0 ≤ g s := mul_nonneg (hn s) (weight_nonneg _)
  have hbd (s : ℝ) : g s ≤ M := (mul_le_mul_of_nonneg_left (weight_le_one _) (hn s)).trans (by simpa using hb s)
  have hm := (hn 0).trans (hb 0)
  have wdiff (s : ℝ) (hs : 1 ≤ s) : dyadicWeight s ≤ dyadicWeight (s+u)+u := by
    have hs' : 1 ≤ s+u := by linarith
    have hprod : (1:ℝ) ≤ s*(s+u) := by simpa using mul_le_mul hs hs' zero_le_one (zero_le_one.trans hs)
    simp only [dyadicWeight,max_eq_right hs,max_eq_right hs']
    have hs₀ := zero_lt_one.trans_le hs
    have hs₀' := zero_lt_one.trans_le hs'
    rw [← one_div,← one_div,show 1/(s+u)+u=(1+u*(s+u))/(s+u) by field_simp]
    apply (div_le_div_iff₀ hs₀ hs₀').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hprod hu]
  have hcomp : Continuous (fun s => f (s+u)) := hf.comp (continuous_id.add continuous_const)
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ) ≤ 2)
    ((hcomp.mul weight_cont).intervalIntegrable ..) (((hg.comp (continuous_id.add continuous_const)).add continuous_const).intervalIntegrable ..)
    (fun (s : ℝ) (hs : s ∈ Icc 1 2) => (mul_le_mul_of_nonneg_left (wdiff s hs.1) (hn (s+u))).trans (by
      dsimp only [g]; rw [mul_add]; exact add_le_add_right (mul_le_mul_of_nonneg_right (hb _) hu) _ : _ ≤ g (s+u)+M*u))
  change dyadicIntegral (fun s => f (s+u)) ≤ ∫ s in (1:ℝ)..2, g (s+u)+M*u at h1
  have hcgu : Continuous (fun s => g (s+u)) := hg.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hcgu.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_const] at h1
  norm_num only [show (2:ℝ)-1=1 by norm_num,one_smul] at h1
  have h2 := intervalIntegral.integral_mono_interval (μ := volume) (f := g) (by linarith : 1 ≤ 1+u)
    (by linarith : 1+u ≤ 2+u) le_rfl (Filter.Eventually.of_forall hnn) (hg.intervalIntegrable ..)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 1 2) (hg.intervalIntegrable 2 (2+u))] at h2
  have h3 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : 2 ≤ 2+u)
    (hg.intervalIntegrable ..) intervalIntegrable_const (fun s _ => hbd s)
  simp only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at h3
  change _ ≤ (∫ s in (1:ℝ)..2,g s)+2*M*u
  linarith only [h1,h2,h3]

theorem dyadicIntegral_add_const (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) :
    dyadicIntegral (fun s => f s+c) = dyadicIntegral f+c*log 2 := by
  rw [← dyadicIntegral_const c]; unfold dyadicIntegral
  simp_rw [add_mul]; rw [intervalIntegral.integral_add (f := fun s => f s * dyadicWeight s) (g := fun s => c * dyadicWeight s) ((hf.mul weight_cont).intervalIntegrable ..)
    ((continuous_const.mul weight_cont).intervalIntegrable ..)]

theorem dyadicIntegral_avg {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (k : ℝ) :
    dyadicIntegral (fun s => (∑ i ∈ S,f i s)/k) = (∑ i ∈ S,dyadicIntegral (f i))/k := by
  unfold dyadicIntegral
  simp_rw [show ∀ s : ℝ, (∑ i ∈ S,f i s)/k * dyadicWeight s = (∑ i ∈ S,f i s * dyadicWeight s)/k by
    intro s; rw [← Finset.sum_mul]; ring]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (s := S) (f := fun i s => f i s * dyadicWeight s) (fun i _ => ((hf i).mul weight_cont).intervalIntegrable ..)]

set_option maxHeartbeats 650000 in
theorem dyadic_periodic_mean (f : Torus → ℝ) (hf : Continuous f) {M B : ℝ} (hB : 0 < B)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M) :
    log 2*(∫ x, f x ∂torusHaar) ≤ dyadicIntegral (fun s : ℝ => f ((B*s:ℝ):Torus))+2*M/B := by
  let d := B⁻¹
  have hd : 0 < d := inv_pos.mpr hB
  let g (s : ℝ) := f ((B*s:ℝ):Torus)
  have hg : Continuous g := hf.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id))
  let Z := ∫ x, f x ∂torusHaar
  have mean (s : ℝ) : (∫ u in (0:ℝ)..d, g (s+u))=d*Z := by
    let F (x : ℝ) := f (x:Torus)
    have eq (u : ℝ) : g (s+u)=F (B*u+B*s) := by dsimp only [g,F]; rw [mul_add,add_comm (B*s)]
    simp_rw [eq]; rw [intervalIntegral.integral_comp_mul_add F hB.ne',mul_zero,zero_add,show B*d=1 from mul_inv_cancel₀ hB.ne',add_comm 1,smul_eq_mul]
    have hm : (volume : Measure Torus)=torusHaar := by simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
    rw [show (∫ x in B*s..B*s+1,F x)=Z by dsimp [F,Z]; rw [AddCircle.intervalIntegral_preimage,hm]]
  let H (p : ℝ × ℝ) := g (p.1+p.2)*dyadicWeight p.1
  have hc : Continuous H := (hg.comp (continuous_fst.add continuous_snd)).mul (weight_cont.comp continuous_fst)
  have hI : Integrable H ((volume.restrict (Ioc 1 2)).prod (volume.restrict (Ioc 0 d))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have swap := integral_integral_swap (f := fun s u => g (s+u)*dyadicWeight s) hI
  have hmass (s : ℝ) : (∫ u in Ioc 0 d,g (s+u)*dyadicWeight s)=d*Z*dyadicWeight s := by
    rw [integral_mul_const,← intervalIntegral.integral_of_le hd.le,mean]
  simp_rw [hmass] at swap
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),show (∫ s in (1:ℝ)..2,d*Z*dyadicWeight s)=d*Z*log 2 from dyadicIntegral_const _,← intervalIntegral.integral_of_le hd.le] at swap
  have shift (u : ℝ) (hu : u ∈ Icc 0 d) : dyadicIntegral (fun s => g (s+u)) ≤ dyadicIntegral g+2*M*d :=
    (dyadicIntegral_shift hg hu.1 (fun s => hn _) (fun s => hb _)).trans (add_le_add_right (mul_le_mul_of_nonneg_left hu.2 (by linarith [ (hn 0).trans (hb 0)] : 0 ≤ 2*M)) _)
  change d*Z*log 2=(∫ u in (0:ℝ)..d,∫ s in Ioc 1 2,g (s+u)*dyadicWeight s) at swap
  have hbound := setIntegral_mono_on (μ := volume) (s := Ioc 0 d) (f := fun u => ∫ s in Ioc 1 2,g (s+u)*dyadicWeight s) (g := fun _ => dyadicIntegral g+2*M*d) hI.integral_prod_right (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun u hu => by simpa only [dyadicIntegral,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)] using shift u (Ioc_subset_Icc_self hu))
  rw [intervalIntegral.integral_of_le hd.le] at swap
  rw [← swap,← intervalIntegral.integral_of_le hd.le,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hbound
  change log 2*Z ≤ dyadicIntegral g+2*M/B
  apply le_of_mul_le_mul_left (a := d) _ hd
  simpa only [div_eq_mul_inv,d,mul_assoc,mul_comm,mul_left_comm] using hbound

end Littlewood
