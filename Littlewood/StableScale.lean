module

public import Littlewood.ScaleSpectrum
public import Littlewood.SignedDistance

@[expose] public section

/-! The two levels of the scale lower bound (2.6) on the actual frequency
arcs. The improved coefficient is absolute. -/
noncomputable section
open Real MeasureTheory Finset
namespace Littlewood

theorem stable_grid_scale :
    ∃ δ : ℝ, 0<δ ∧ ∀ k : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ (P : ProgressionSum) (q : ℕ) [NeZero q]
      (y : ℝ), P.length ≤ k → (∀ u ∈ P,u.progression.step=q) → 0 < y → y ≤ 1 →
      (2*k:ℝ)/y < (activeSupport P).card →
      let E := clusterError (clusterScales (univ.image (endpointRow P q))) y
      let L := (2*π*y/log 2)*(∫ s in (1:ℝ)..2,gridMass P (q := q) (s*y))+C*E
      4/π ≤ L ∧ (32*(k:ℝ)^3/y < signedDistance P → 4/π+δ ≤ L) := by
  classical
  obtain ⟨δ,hδ,split⟩ := common_step_cluster_dichotomy
  refine ⟨δ,hδ,?_⟩; intro k
  let C := 4/π+δ+residueScaleCost k
  have cpos : 0 ≤ C := by have h := residueScaleCost_nonneg k; dsimp only [C]; positivity
  refine ⟨C,cpos,?_⟩; intro P q inst y hk hs hy hy₁ size E L
  have hE := clusterError_pos (univ.image (endpointRow P q)) hy
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  have hmass : 0 ≤ (2*π*y/log 2)*(∫ s in (1:ℝ)..2,gridMass P (q := q) (s*y)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
      (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (sum_nonneg (fun _ _ => norm_nonneg _))))
  by_cases small : E ≤ 1
  · have cmp : (P.length:ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨r,R,close,_,hz,base,alt⟩ := split P q y hs hy
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 2)) hy.le).trans_lt size) small
    have low := single_le_sum (s := clusterScales (univ.image (endpointRow P q)))
      (f := fun d => sqrt (min (y/d) (d/y))) (fun d _ => sqrt_nonneg _) (mem_insert_self 1 _)
    change sqrt (min (y/1) (1/y)) ≤ E at low
    rw [div_one,min_eq_left (hy₁.trans ((le_div_iff₀ hy).mpr (by simpa using hy₁)))] at low
    have hyE : y ≤ E := (by nlinarith only [sq_sqrt hy.le,mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hy₁) (sqrt_nonneg y),one_mul (sqrt y)] : y ≤ sqrt y).trans low
    have bound := groupedMean_le_gridMass P hs r R y E hy hE small hyE close hz
    have budget : residueScaleCost P.length ≤ C := by
      have coeff : 0 ≤ (4*π+4+log 2)/log 2 := by positivity
      have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 2)) coeff
      change residueScaleCost P.length ≤ residueScaleCost k at a
      dsimp only [C]; linarith only [a,hδ,show (0:ℝ) ≤ 4/π by positivity]
    have full := bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right budget hE.le) _)
    refine ⟨base.trans full,?_⟩; intro dist
    rcases alt with big|⟨p,e,u,he,hu,fit⟩
    · exact big.trans full
    have hfit := fit (activeSupport P ∪ p.points)
    have hd : (signedDistance P:ℝ) ≤ (modulatedError P p e u:ℝ) := by exact_mod_cast signedDistance_le P p e u he hu
    exact False.elim ((not_le_of_gt dist) ((hd.trans hfit).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cmp 3) (by norm_num)) hy.le)))
  · have hC : 4/π+δ ≤ C := le_add_of_nonneg_right (residueScaleCost_nonneg k)
    have large : 4/π+δ ≤ L := by
      exact hC.trans ((le_mul_of_one_le_right cpos (le_of_not_ge small)).trans (le_add_of_nonneg_left hmass))
    exact ⟨(le_add_of_nonneg_right hδ.le).trans large,fun _ => large⟩

end Littlewood
