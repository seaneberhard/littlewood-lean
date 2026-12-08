module

public import Littlewood.EndpointClusters
public import Littlewood.SeparatedWaves

@[expose] public section

/-! Actual integer jumps and their exponential sum for a list of signed intervals. -/
noncomputable section
open Finset Real
namespace Littlewood

abbrev EndIndex (P : ProgressionSum) := Fin P.length × Bool

def intervalEnd (P : ProgressionSum) (i : EndIndex P) : ℤ :=
  let p := (P.get i.1).progression
  if i.2 then p.first+p.length else p.first

def intervalJump (P : ProgressionSum) (i : EndIndex P) : ℤ :=
  let v : ℤ := if (P.get i.1).positive then 1 else -1
  if i.2 then -v else v

theorem intervalJump_total (P : ProgressionSum) : ∑ i, intervalJump P i=0 := by
  rw [Fintype.sum_prod_type]; simp [intervalJump,Fintype.sum_bool]

theorem intervalJump_weight (P : ProgressionSum) :
    ∑ i, ‖(intervalJump P i:ℂ)‖ = 2*P.length := by
  have unit (i : EndIndex P) : ‖(intervalJump P i:ℂ)‖=1 := by
    dsimp only [intervalJump]; split <;> split <;> norm_num
  simp_rw [unit]
  simp [EndIndex,Fintype.card_prod,mul_comm]

theorem mem_unit_interval (p : AP) (hp : p.step=1) (n : ℤ) :
    n ∈ p.points ↔ p.first ≤ n ∧ n < p.first+p.length := by
  constructor
  · intro hn; obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    simp only [mem_range] at hj; simp only [hp,Nat.cast_one,mul_one]; omega
  · rintro ⟨hlo,hhi⟩; refine mem_image.mpr ⟨(n-p.first).toNat,mem_range.mpr (by omega),?_⟩
    simp only [hp,Nat.cast_one,mul_one]; omega

theorem intervalJump_prefix (P : ProgressionSum) (hs : ∀ u ∈ P,u.progression.step=1) (n : ℤ) :
    jumpPrefix univ (intervalJump P) (intervalEnd P) n=value P n := by
  rw [jumpPrefix,Fintype.sum_prod_type,value,← Fin.sum_univ_fun_getElem P (fun u => u.value n)]
  apply sum_congr rfl; intro i _
  change (∑ b : Bool, if intervalEnd P (i,b) ≤ n then intervalJump P (i,b) else 0)=(P.get i).value n
  have hm := mem_unit_interval (P.get i).progression (hs _ (List.get_mem ..)) n
  have hl : (0:ℤ) ≤ (P.get i).progression.length := by positivity
  simp only [Fintype.sum_bool,intervalEnd,intervalJump,Bool.false_eq_true,if_false,if_true,Term.value,indicator,hm]
  split_ifs <;> omega

theorem wave_int_mul (n : ℤ) (s : ℝ) : wave (n*s)=fourier n (s:Torus) := by
  simp only [wave,fourier_apply,one_zsmul,← AddCircle.coe_zsmul,zsmul_eq_mul]

theorem intervalJump_spectrum (P : ProgressionSum) (hs : ∀ u ∈ P,u.progression.step=1) (s : ℝ) :
    waveSum univ (fun i => (intervalJump P i:ℂ)) (fun i => (intervalEnd P i:ℝ)) s =
      (1-wave s)*progressionSpectrum P (s:Torus) := by
  rw [waveSum,Fintype.sum_prod_type,progressionSpectrum_terms,mul_sum]
  apply sum_congr rfl; intro i _
  let p := (P.get i).progression
  let v : ℤ := if (P.get i).positive then 1 else -1
  have hv : (v:ℂ)=if (P.get i).positive then 1 else -1 := by dsimp only [v]; split <;> norm_num
  have step : p.step=1 := hs _ (List.get_mem ..)
  simp only [Fintype.sum_bool,intervalEnd,intervalJump,Bool.false_eq_true,if_false,if_true,Int.cast_neg,Int.cast_add,Int.cast_natCast]
  change -(v:ℂ)*wave (((p.first:ℝ)+p.length)*s)+(v:ℂ)*wave (p.first*s) =
    (1-wave s)*((if (P.get i).positive then 1 else -1)*positiveSum p.points (s:Torus))
  rw [← hv,progression_geom_sum,step,Nat.cast_one,← wave_int_mul,add_mul,wave_add,wave_nat_mul]
  change _=(1-wave s)*((v:ℂ)*(wave (p.first*s)*∑ j ∈ range p.length,(wave s)^j))
  linear_combination (-(v:ℂ)*wave (p.first*s))*(geom_sum_mul (wave s) p.length).symm

end Littlewood
