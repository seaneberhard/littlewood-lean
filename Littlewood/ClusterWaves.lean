module

public import Littlewood.SeparatedWaves
public import Littlewood.EndpointClusters

@[expose] public section

noncomputable section
open Finset Real MeasureTheory
namespace Littlewood

theorem wave_chord_le (s u : ℝ) : ‖wave s-wave u‖ ≤ 2*π*|s-u| := by
  rw [show wave s-wave u=(wave (s-u)-1)*wave u by rw [sub_mul,one_mul,← wave_add,sub_add_cancel],
    norm_mul,norm_wave,mul_one]
  have h := (fourier_chord_bounds (-((s-u:ℝ):Torus))).2
  rw [norm_neg] at h
  simpa only [wave,fourier_apply,neg_one_zsmul,neg_neg,one_zsmul,norm_neg,norm_sub_rev (1:ℂ)] using
    h.trans (mul_le_mul_of_nonneg_left (show ‖((s-u:ℝ):Torus)‖ ≤ |s-u| from QuotientAddGroup.norm_mk_le_norm)
      (by positivity))

theorem endpoint_integer_mean (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (M : ℝ) :
    4/π ≤ ∫ x, endpointEnvelope (a:ℂ) (b:ℂ) M x ∂torusHaar := by
  have h1 (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n:ℂ)‖ := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
  have he (x : Torus) : ‖(a:ℂ)+(b:ℂ)*fourier (-1) x‖ = ‖(a:ℂ)+(b:ℂ)*fourier 1 x‖ := by
    rw [fourier_neg,← Complex.norm_conj ((a:ℂ)+(b:ℂ)*fourier 1 x)]
    simp only [map_add,map_mul,map_intCast]
  have c := two_endpoint_mean (a:ℂ) (b:ℂ)
  simp_rw [he] at c
  have clo : Continuous (fun x : Torus => ‖(a:ℂ)+(b:ℂ)*fourier 1 x‖) := (continuous_const.add (continuous_const.mul (fourier (T := (1:ℝ)) 1).continuous)).norm
  have hmono := integral_mono (clo.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _))
    ((endpointEnvelope_continuous a b M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => le_max_left ‖(a:ℂ)+(b:ℂ)*fourier 1 x‖ M)
  apply le_trans _ (c.trans hmono)
  exact (by ring : 4/π=(2/π)*(1+1)).le.trans (mul_le_mul_of_nonneg_left (add_le_add (h1 a ha) (h1 b hb)) (by positivity))

private theorem mass_regroup {ι : Type*} [Fintype ι] (v r : ι → ℤ) (R : Finset ℤ)
    (hz : ∀ a ∉ R,jumpMass univ v r a=0) (g : ℤ → ℂ) :
    ∑ i,(v i:ℂ)*g (r i) = ∑ a ∈ R,(jumpMass univ v r a:ℂ)*g a := by
  classical
  let U := R ∪ univ.image r
  have hr (i : ι) (_ : i ∈ univ) : r i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  rw [← sum_fiberwise_of_maps_to hr,sum_subset (f := fun a => (jumpMass univ v r a:ℂ)*g a) (s₁ := R) (s₂ := U) subset_union_left
    (fun a _ ha => by simp only [hz a ha,Int.cast_zero,zero_mul])]
  apply sum_congr rfl; intro a _; rw [jumpMass,Int.cast_sum,sum_mul]
  apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]

theorem cluster_weight_le {ι : Type*} [Fintype ι] (v r : ι → ℤ) (R : Finset ℤ) :
    ∑ a ∈ R,‖(jumpMass univ v r a:ℂ)‖ ≤ ∑ i, ‖(v i:ℂ)‖ := by
  classical
  let U := R ∪ univ.image r
  have hr (i : ι) (_ : i ∈ univ) : r i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  apply (sum_le_sum_of_subset_of_nonneg (s := R) (t := U) subset_union_left (fun a _ _ => norm_nonneg (jumpMass univ v r a:ℂ))).trans
  rw [← sum_fiberwise_of_maps_to hr]
  apply sum_le_sum; intro a _; rw [jumpMass,Int.cast_sum]; exact norm_sum_le .. 

theorem cluster_wave_compare {ι : Type*} [Fintype ι] (v f r : ι → ℤ) (R : Finset ℤ)
    (hz : ∀ a ∉ R,jumpMass univ v r a=0) {y E : ℝ} (hy : 0 ≤ y)
    (he : ∀ i, |(f i:ℝ)-r i| *y ≤ E) (s : ℝ) (hs : s ∈ Set.Icc 1 2) :
    ‖waveSum R (fun a => (jumpMass univ v r a:ℂ)) (fun a => (a:ℝ)*y) s‖ ≤
      ‖waveSum univ (fun i => (v i:ℂ)) (fun i => (f i:ℝ)*y) s‖ + 4*π*(∑ i,‖(v i:ℂ)‖)*E := by
  classical
  let a (i : ι) := (v i:ℂ)*wave ((r i:ℝ)*y*s)
  let b (i : ι) := (v i:ℂ)*wave ((f i:ℝ)*y*s)
  have row (i : ι) : ‖a i-b i‖ ≤ ‖(v i:ℂ)‖*(4*π*E) := by
    rw [show a i-b i=(v i:ℂ)*(wave ((r i:ℝ)*y*s)-wave ((f i:ℝ)*y*s)) by dsimp only [a,b]; ring,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (wave_chord_le ..).trans
    rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg (zero_le_one.trans hs.1),abs_sub_comm (r i:ℝ)]
    have hh := mul_le_mul (he i) hs.2 (zero_le_one.trans hs.1) ((mul_nonneg (abs_nonneg _) hy).trans (he i))
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π)]
  have h := (norm_sum_le univ (fun i => a i-b i)).trans (sum_le_sum (fun i _ => row i))
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := norm_add_le (∑ i,b i) ((∑ i,a i)-(∑ i,b i))
  rw [add_sub_cancel _ _] at ht
  change ‖∑ a ∈ R,(jumpMass univ v r a:ℂ)*wave ((a:ℝ)*y*s)‖ ≤ _
  rw [← mass_regroup v r R hz]
  change ‖∑ i,a i‖ ≤ ‖∑ i,b i‖+_
  linarith only [h,ht]

end Littlewood
