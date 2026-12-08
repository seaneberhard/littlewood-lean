module

public import Littlewood.FrequencyFilter
public import Littlewood.DyadicAveraging

@[expose] public section

/-! Lemma 2.22 for arbitrary separated real frequencies. The finite
set of indices need not be presented in increasing order. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

def endpointEnvelope (a b : ℂ) (M : ℝ) (x : Torus) := max ‖a+b*fourier 1 x‖ M

theorem endpointEnvelope_continuous (a b : ℂ) (M : ℝ) : Continuous (endpointEnvelope a b M) :=
  (continuous_const.add (continuous_const.mul (fourier (T := (1:ℝ)) 1).continuous)).norm.max continuous_const

private theorem ceil_filter {Γ B : ℝ} (hg : 1 ≤ Γ) (hb : Γ ≤ B) :
    ∃ L : ℕ, 0 < L ∧ (∀ j ∈ range L,(j:ℝ)/B ≤ 1/sqrt Γ) ∧ 1/(2*(Γ/B)*L) ≤ 1/sqrt Γ := by
  have hG := zero_lt_one.trans_le hg
  have hB := hG.trans_le hb
  have hr := sqrt_pos.mpr hG
  let L := ⌈B/sqrt Γ⌉₊
  have above := (Nat.le_ceil (B/sqrt Γ) : B/sqrt Γ ≤ (L:ℝ))
  refine ⟨L,Nat.cast_pos.mp ((div_pos hB hr).trans_le above),?_,?_⟩
  · intro j hj
    have h := Nat.lt_ceil.mp (mem_range.mp hj : j < ⌈B/sqrt Γ⌉₊)
    exact (div_le_div_iff₀ hB hr).mpr (by linarith only [(lt_div_iff₀ hr).mp h])
  · have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp above) hr.le
    have eq : ((L:ℝ)*sqrt Γ)*sqrt Γ=L*Γ := by rw [mul_assoc,Real.mul_self_sqrt hG.le]
    rw [eq] at h'
    have hL := (div_pos hB hr).trans_le above
    apply one_div_le_one_div_of_le hr
    rw [show 2*(Γ/B)*L=(2*Γ*L)/B by ring]
    apply (le_div_iff₀ hB).mpr
    nlinarith only [h',mul_nonneg hG.le hL.le]

/-- Lemma 2.22. The first and last frequencies are specified by l and r.
The supremum in the envelope ranges over all interior coefficient norms. -/
theorem separated_frequency_average {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℂ) (f : ι → ℝ)
    {l r : ι} (hl : l ∈ S) (hr : r ∈ S) (hne : l ≠ r) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hrange : ∀ j ∈ S, f l ≤ f j ∧ f j ≤ f r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Γ ≤ |f i-f j|) :
    let M := S.sup' ⟨l,hl⟩ (fun i => if i=l ∨ i=r then 0 else ‖z i‖)
    (∫ x, endpointEnvelope (z l) (z r) M x ∂torusHaar) -
      ((4+log 2)/log 2)*(∑ i ∈ S,‖z i‖)/sqrt Γ ≤
      (∫ s in (1:ℝ)..2, ‖waveSum S z f s‖/s)/log 2 := by
  classical
  intro M
  let B := f r-f l
  have hsL (j) (hj : j ∈ S) (hd : j ≠ l) : Γ ≤ f j-f l := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hrange j hj).1)] using hsep j hj l hl hd
  have hsR (j) (hj : j ∈ S) (hd : j ≠ r) : Γ ≤ f r-f j := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hrange j hj).2)] using hsep r hr j hj hd.symm
  have hGB : Γ ≤ B := hsL r hr hne.symm
  have hg := zero_lt_one.trans_le hΓ
  have hB := hg.trans_le hGB
  let δ := Γ/B
  have hδ : 0 < δ := div_pos hg hB
  obtain ⟨L,hL,hjL,herror⟩ := ceil_filter hΓ hGB
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  let σ := ∑ j ∈ S, ‖z j‖
  have hσ : 0 ≤ σ := sum_nonneg (fun j _ => norm_nonneg _)
  let g (s : ℝ) := ‖waveSum S z f s‖
  let avg (s : ℝ) := (∑ h ∈ range L,g (s+h/B))/(L:ℝ)
  let Φ := endpointEnvelope (z l) (z r) M
  have hΦ := endpointEnvelope_continuous (z l) (z r) M
  have normDist (v : ℝ) (hlo : Γ ≤ |v|) (hhi : |v| ≤ B-Γ) : δ ≤ ‖((v/B:ℝ):Torus)‖ := by
    apply circle_frequency_distance
    · rw [abs_div,abs_of_pos hB]; exact div_le_div_of_nonneg_right hlo hB.le
    · rw [abs_div,abs_of_pos hB]; apply (div_le_iff₀ hB).mpr
      dsimp only [δ]; rw [sub_mul,div_mul_cancel₀ _ hB.ne',one_mul]; exact hhi
  have per (s : ℝ) : Φ ((B*s:ℝ):Torus) ≤ avg s+σ/sqrt Γ := by
    let H := avg s+σ/(2*δ*L)
    have err : H ≤ avg s+σ/sqrt Γ := by
      apply add_le_add_right
      simpa only [δ,σ,one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left herror hσ
    have ends : ‖z l+z r*wave (B*s)‖ ≤ H := by
      have filt := filtered_block S {l,r} z f hL hB hδ (a := f l) (insert_subset hl (singleton_subset_iff.mpr hr))
        (by intro j hj; rcases mem_insert.mp hj with rfl|hj
            · simp
            · have eq := mem_singleton.mp hj; subst j; change wave (B/B)=1; simp [hB.ne'])
        (by intro j hj
            obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
            have h₁ : j ≠ l := fun h => hn (h ▸ mem_insert_self ..)
            have h₂ : j ≠ r := fun h => hn (h ▸ mem_insert_of_mem (mem_singleton_self _))
            apply normDist; all_goals rw [abs_of_nonneg (sub_nonneg.mpr (hrange j hs).1)]
            · exact hsL j hs h₁
            · dsimp [B]; linarith only [hsR j hs h₂]) s
      simpa only [sum_insert (by simpa using hne : l ∉ ({r}:Finset ι)),sum_singleton,sub_self,zero_mul,wave_zero,mul_one,B,H,σ,δ,avg,g] using filt
    apply (max_le ends _).trans err
    apply Finset.sup'_le
    intro i hi
    split_ifs with hend
    · exact (norm_nonneg _).trans ends
    · obtain ⟨il,ir⟩ := not_or.mp hend
      have filt := filtered_block S {i} z f hL hB hδ (a := f i) (singleton_subset_iff.mpr hi)
        (by intro j hj; obtain rfl := mem_singleton.mp hj; simp)
        (by intro j hj
            obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
            apply normDist _ (hsep j hs i hi (by simpa using hn))
            apply abs_le.mpr; dsimp only [B]; constructor <;> linarith only [hsL i hi il,hsR i hi ir,(hrange j hs).1,(hrange j hs).2]) s
      simpa only [sum_singleton,sub_self,zero_mul,wave_zero,mul_one,H,σ,δ,avg,g] using filt
  have hpair : ‖z l‖+‖z r‖ ≤ σ := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖z i‖) (insert_subset hl (singleton_subset_iff.mpr hr)) (fun i _ _ => norm_nonneg (z i))
    simpa only [sum_insert (by simpa using hne : l ∉ ({r}:Finset ι)),sum_singleton] using h
  have hΦn (x : Torus) : 0 ≤ Φ x := (norm_nonneg _).trans (le_max_left ..)
  have hΦb (x : Torus) : Φ x ≤ σ := by
    apply max_le
    · apply (norm_add_le _ _).trans; simpa only [norm_mul,norm_character,mul_one] using hpair
    · apply sup'_le; intro i hi; split_ifs; exact hσ; exact single_le_sum (fun j _ => norm_nonneg (z j)) hi
  have hgC : Continuous g := (waveSum_continuous S z f).norm
  have hA : Continuous avg := (continuous_finsetSum _ (fun h _ => hgC.comp (continuous_id.add continuous_const))).div_const _
  have lower := dyadic_periodic_mean Φ hΦ hB hΦn hΦb
  have middle := dyadicIntegral_mono (hΦ.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id))) (hA.add continuous_const) per
  change dyadicIntegral (fun s : ℝ => Φ ((B*s:ℝ):Torus)) ≤ dyadicIntegral (fun s => avg s+σ/sqrt Γ) at middle
  rw [dyadicIntegral_add_const _ hA] at middle
  have row (h : ℕ) (hh : h ∈ range L) :
      dyadicIntegral (fun s => g (s+h/B)) ≤ dyadicIntegral g+2*σ/sqrt Γ := by
    apply (dyadicIntegral_shift hgC (div_nonneg (Nat.cast_nonneg _) hB.le) (fun s => norm_nonneg _) (waveSum_norm_le S z f)).trans
    apply add_le_add_right
    simpa only [δ,σ,one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (hjL h hh) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hσ)
  have upper : dyadicIntegral avg ≤ dyadicIntegral g+2*σ/sqrt Γ := by
    rw [show dyadicIntegral avg=(∑ h ∈ range L,dyadicIntegral (fun s : ℝ => g (s+h/B)))/(L:ℝ) from
      dyadicIntegral_avg _ _ (fun h => hgC.comp (continuous_id.add continuous_const)) _]
    exact (div_le_div_of_nonneg_right (sum_le_sum row) hLr.le).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ hLr.ne'])
  have hroot : sqrt Γ ≤ B := le_trans (by nlinarith only [sq_sqrt hg.le,sq_nonneg (sqrt Γ-1),hΓ, mul_le_mul_of_nonneg_left hΓ (sqrt_nonneg Γ), (Real.one_le_sqrt.mpr hΓ)] : sqrt Γ ≤ Γ) hGB
  have last := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*σ) (sqrt_pos.mpr hg) hroot
  have logpos : 0 < log 2 := log_pos (by norm_num)
  rw [← dyadicIntegral_eq]
  apply (le_div_iff₀ logpos).mpr
  change ((∫ x, Φ x ∂torusHaar)-_)*log 2 ≤ dyadicIntegral g
  rw [sub_mul,show (4+log 2)/log 2*σ/sqrt Γ*log 2=(4+log 2)*σ/sqrt Γ by field_simp; ring]
  simp only [div_eq_mul_inv] at lower middle upper last ⊢
  linarith only [lower,middle,upper,last]

end Littlewood
