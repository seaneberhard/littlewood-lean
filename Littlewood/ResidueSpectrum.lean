module

public import Littlewood.ResidueJumps
public import Littlewood.ClusterWaves

@[expose] public section

/-! Fourier comparison between the grouped residue jumps and the
original progression polynomial on every translate of a frequency arc. -/
noncomputable section
open Finset Real
namespace Littlewood

def gridArc {q : ℕ} [NeZero q] (j : ZMod q) (s : ℝ) : Torus :=
  ZMod.toAddCircle (-j)+((s/q:ℝ):Torus)

private def phaseEnd (P : ProgressionSum) (q : ℕ) (i : EndIndex P) : ℝ :=
  let p := (P.get i.1).progression
  (p.first:ℝ)/q+(if i.2 then (p.length:ℝ) else 0)

private def residueWeight {ι : Type*} {q : ℕ} [NeZero q] (w : ι → ℤ) (b : ι → ZMod q) (j : ZMod q) (i : ι) : ℂ :=
  (w i:ℂ)*ZMod.stdAddChar (-(b i*j))

private theorem char_gridArc {q : ℕ} [NeZero q] (n : ℤ) (j : ZMod q) (s : ℝ) :
    fourier n (gridArc j s)=ZMod.stdAddChar (-((n:ZMod q)*j))*wave (((n:ℝ)/q)*s) := by
  have h (a b : Torus) : fourier n (a+b)=fourier n a*fourier n b := by simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [gridArc,h,char_at_grid,show (-(j:ZMod q))*(n:ZMod q)= -((n:ZMod q)*j) by ring,
    show ((n:ℝ)/q)*s=n*(s/q) by ring,wave_int_mul]

private theorem full_residue_spectrum (P : ProgressionSum) {q : ℕ} [NeZero q] (hs : ∀ u ∈ P,u.progression.step=q)
    (j : ZMod q) (s : ℝ) :
    waveSum univ (residueWeight (intervalJump P) (endpointResidue P q) j) (phaseEnd P q) s =
      (1-wave s)*progressionSpectrum P (gridArc j s) := by
  rw [waveSum,Fintype.sum_prod_type,progressionSpectrum_terms,mul_sum]
  apply sum_congr rfl; intro i _
  let p := (P.get i).progression
  let v : ℤ := if (P.get i).positive then 1 else -1
  let χ : ℂ := ZMod.stdAddChar (-((p.first:ZMod q)*j))
  have hv : (v:ℂ)=if (P.get i).positive then 1 else -1 := by dsimp only [v]; split <;> norm_num
  have step : p.step=q := hs _ (List.get_mem ..)
  have hq : fourier (q:ℤ) (gridArc j s)=wave s := by
    rw [char_gridArc]; simp [NeZero.ne q]
  simp only [Fintype.sum_bool,phaseEnd,residueWeight,intervalJump,endpointResidue,Bool.false_eq_true,if_true,if_false,add_zero,Int.cast_neg]
  change -(v:ℂ)*χ*wave (((p.first:ℝ)/q+p.length)*s)+(v:ℂ)*χ*wave ((p.first/q)*s)=
    (1-wave s)*((if (P.get i).positive then 1 else -1)*positiveSum p.points (gridArc j s))
  rw [← hv,progression_geom_sum,step,hq,char_gridArc,add_mul,wave_add,wave_nat_mul]
  change _=(1-wave s)*((v:ℂ)*(χ*wave ((p.first/q)*s)*∑ k ∈ range p.length,(wave s)^k))
  linear_combination (-(v:ℂ)*χ*wave ((p.first/q)*s))*(geom_sum_mul (wave s) p.length).symm

private theorem end_rounding (P : ProgressionSum) {q : ℕ} [NeZero q] (i : EndIndex P) :
    |phaseEnd P q i-(endpointRow P q i:ℝ)| ≤ 1 := by
  let n := (P.get i.1).progression.first
  have h0 : (0:ℤ)<q := by exact_mod_cast NeZero.pos q
  have qr : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have id : (n:ℝ)=(q:ℝ)*((n/(q:ℤ):ℤ):ℝ)+(n%(q:ℤ):ℤ) := by exact_mod_cast (Int.mul_ediv_add_emod n (q:ℤ)).symm
  have lo : (0:ℝ) ≤ (n%(q:ℤ):ℤ) := by exact_mod_cast Int.emod_nonneg n h0.ne'
  have hi : ((n%(q:ℤ):ℤ):ℝ) ≤ q := by exact_mod_cast (Int.emod_lt_of_pos n h0).le
  have e : (n:ℝ)/q-((n/(q:ℤ):ℤ):ℝ)=((n%(q:ℤ):ℤ):ℝ)/q := by apply (sub_eq_iff_eq_add).mpr; field_simp; linarith only [id]
  have h : |(n:ℝ)/q-((n/(q:ℤ):ℤ):ℝ)| ≤ 1 := by rw [e,abs_of_nonneg (div_nonneg lo qr.le)]; exact (div_le_one qr).mpr hi
  dsimp only [phaseEnd,endpointRow]; split <;> push_cast <;> simpa only [add_sub_add_right_eq_sub,add_zero] using h

private theorem residueMass_dft {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (w r : ι → ℤ)
    (b : ι → ZMod q) (j : ZMod q) (a : ℤ) : residueDFT (residueMass w r b a) j =
      ∑ i ∈ univ.filter (fun i => r i=a),residueWeight w b j i := by
  classical
  simp only [residueDFT,ZMod.dft_apply,smul_eq_mul,residueMass,Int.cast_sum,mul_sum]
  rw [sum_comm,sum_filter]; apply sum_congr rfl; intro i _
  by_cases eq : r i=a
  · simp [eq,ite_and,mul_ite,residueWeight,mul_comm]
  · simp [eq]


theorem residueMass_weight (P : ProgressionSum) {q : ℕ} [NeZero q] (r : EndIndex P → ℤ) (R : Finset ℤ) (j : ZMod q) :
    (∑ a ∈ R,‖residueDFT (residueMass (intervalJump P) r (endpointResidue P q) a) j‖) ≤ 2*P.length := by
  classical
  let c := residueWeight (intervalJump P) (endpointResidue P q) j
  let U := R ∪ univ.image r
  have hi (i : EndIndex P) (_ : i ∈ univ) : r i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  apply (sum_le_sum_of_subset_of_nonneg (s := R) (t := U) subset_union_left (fun a _ _ => norm_nonneg _)).trans
  simp_rw [residueMass_dft]
  apply (sum_le_sum (fun a (_ : a ∈ U) => norm_sum_le _ _)).trans
  change (∑ a ∈ U,∑ i ∈ univ.filter (fun i => r i=a), ‖c i‖) ≤ _
  rw [sum_fiberwise_of_maps_to hi]
  simp only [c,residueWeight,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact (intervalJump_weight P).le

private theorem grouped_wave_eq {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (w r : ι → ℤ)
    (b : ι → ZMod q) (R : Finset ℤ) (hz : ∀ a ∉ R,residueMass w r b a=0) (j : ZMod q) (s : ℝ) :
    waveSum R (fun a => residueDFT (residueMass w r b a) j) (fun a => (a:ℝ)) s =
      waveSum univ (residueWeight w b j) (fun i => (r i:ℝ)) s := by
  classical
  let U := R ∪ univ.image r
  have hr (i : ι) (_ : i ∈ univ) : r i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  rw [waveSum,waveSum,sum_subset (f := fun a => residueDFT (residueMass w r b a) j*wave ((a:ℝ)*s))
    (s₁ := R) (s₂ := U) subset_union_left (fun a _ ha => by simp [hz _ ha,residueDFT,ZMod.dft_apply]),← sum_fiberwise_of_maps_to hr]
  apply sum_congr rfl; intro a _
  rw [residueMass_dft,sum_mul]; apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]

/-- The pointwise comparison underlying (2.5) and (2.6). The constant
1 in the displacement accounts for the residue's fractional location. -/
theorem residue_spectrum_comparison (P : ProgressionSum) {q : ℕ} [NeZero q] (hs : ∀ u ∈ P,u.progression.step=q)
    (r : EndIndex P → ℤ) (R : Finset ℤ)
    (hz : ∀ a ∉ R,residueMass (intervalJump P) r (endpointResidue P q) a=0)
    (j : ZMod q) (s : ℝ) :
    ‖waveSum R (fun a => residueDFT (residueMass (intervalJump P) r (endpointResidue P q) a) j) (fun a => (a:ℝ)) s‖ ≤
      ‖1-wave s‖*‖progressionSpectrum P (gridArc j s)‖+
      2*π*|s| *(∑ i, (|(r i:ℝ)-endpointRow P q i|+1)) := by
  rw [grouped_wave_eq _ _ _ R hz,← norm_mul,← full_residue_spectrum P hs]
  let c := residueWeight (intervalJump P) (endpointResidue P q) j
  let a (i : EndIndex P) := c i*wave ((r i:ℝ)*s)
  let b (i : EndIndex P) := c i*wave (phaseEnd P q i*s)
  have nn (i : EndIndex P) : ‖c i‖=1 := by
    dsimp only [c,residueWeight]; rw [norm_mul]; simp only [ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
    dsimp only [intervalJump]; split <;> split <;> norm_num
  have row (i : EndIndex P) : ‖a i-b i‖ ≤ (2*π*|s|)*(|(r i:ℝ)-endpointRow P q i|+1) := by
    dsimp only [a,b]; rw [← mul_sub,norm_mul,nn,one_mul]
    apply (wave_chord_le ..).trans; rw [← sub_mul,abs_mul,mul_left_comm (2*π)]
    have h := abs_sub_le (r i:ℝ) (endpointRow P q i:ℝ) (phaseEnd P q i)
    rw [abs_sub_comm (endpointRow P q i:ℝ)] at h
    have dist := h.trans (add_le_add_right (end_rounding P i) _)
    exact (by ring : |(r i:ℝ)-phaseEnd P q i| *(2*π*|s|)=(2*π*|s|)*|(r i:ℝ)-phaseEnd P q i|).le.trans
      (mul_le_mul_of_nonneg_left dist (by positivity))
  change ‖∑ i,a i‖ ≤ ‖∑ i,b i‖+_
  have h := (norm_sum_le univ (fun i => a i-b i)).trans (sum_le_sum (fun i _ => row i))
  rw [sum_sub_distrib,← mul_sum] at h
  exact (norm_le_insert' _ _).trans (add_le_add_right h _)

end Littlewood
