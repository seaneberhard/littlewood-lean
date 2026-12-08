module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! An uncentred weak (1,1) covering estimate on the line.
The constant 4 suffices for selecting the scale in Theorem 3.15. -/
noncomputable section
open MeasureTheory Set Metric Real
namespace Littlewood

/-- Every open interval containing r has closed-interval mass at most B times
its length. Using closed balls also works for measures with atoms. -/
def GoodAt (μ : Measure ℝ) (B r : ℝ) : Prop :=
  ∀ c d : ℝ, r ∈ ball c d → μ.real (closedBall c d) ≤ B * (2*d)

theorem exists_goodAt (μ : Measure ℝ) [IsFiniteMeasure μ] {B a b : ℝ}
    (hB : 0 < B) (hab : a ≤ b) (h : 4 * μ.real univ < B*(b-a)) :
    ∃ r ∈ Icc a b, GoodAt μ B r := by
  classical
  by_contra! hn
  have hbad (r : Icc a b) : ∃ c d : ℝ, (r : ℝ) ∈ ball c d ∧
      B*(2*d) < μ.real (closedBall c d) := by
    simpa only [GoodAt, not_forall, not_le, exists_prop] using hn (r : ℝ) r.property
  choose c d hmem hmass using hbad
  have hd (r : Icc a b) : 0 < d r := (dist_nonneg.trans_lt (mem_ball.mp (hmem r)))
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun i : Icc a b => ball (c i) (d i))
    (fun _ => isOpen_ball) (fun r hr => mem_iUnion.mpr ⟨⟨r,hr⟩, hmem ⟨r,hr⟩⟩)
  obtain ⟨u, hus, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (s : Set (Icc a b)) c d (μ.real univ / B) (fun i _ => by
      apply (le_div_iff₀ hB).mpr
      have := (hmass i).trans_le (measureReal_mono (subset_univ _))
      nlinarith [mul_pos hB (hd i)]) 4 (by norm_num)
  let U := (s.finite_toSet.subset hus).toFinset
  have hU : (U : Set (Icc a b)) = u := Set.Finite.coe_toFinset _
  have hcover : Icc a b ⊆ ⋃ i ∈ U, closedBall (c i) (4*d i) := by
    intro r hr
    obtain ⟨i, hi, hir⟩ := mem_iUnion₂.mp (hs hr)
    obtain ⟨j, hj, hij⟩ := hcov i hi
    exact mem_iUnion₂.mpr ⟨j, show j ∈ (U : Set _) by rwa [hU], hij (ball_subset_closedBall hir)⟩
  have hlen : b-a ≤ ∑ i ∈ U, 4*(2*d i) := by
    calc
      b-a = volume.real (Icc a b) := (Real.volume_real_Icc_of_le hab).symm
      _ ≤ volume.real (⋃ i ∈ U, closedBall (c i) (4*d i)) :=
        measureReal_mono hcover (measure_biUnion_lt_top U.finite_toSet (fun i _ =>
          (measure_closedBall_lt_top (x := c i) (r := 4*d i)))).ne
      _ ≤ _ := by
        convert measureReal_biUnion_finset_le (μ := volume) U (fun i => closedBall (c i) (4*d i)) using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.volume_real_closedBall (mul_nonneg (by norm_num) (hd i).le)]
        ring
  have hsum : ∑ i ∈ U, μ.real (closedBall (c i) (d i)) ≤ μ.real univ := by
    have hdis' : (U : Set _).PairwiseDisjoint (fun i => closedBall (c i) (d i)) := hU ▸ hdis
    rw [← measureReal_biUnion_finset hdis' (fun _ _ => measurableSet_closedBall)]
    exact measureReal_mono (subset_univ _)
  have hbound : B * ∑ i ∈ U, 2*d i ≤ μ.real univ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _ => (hmass i).le)).trans hsum
  rw [← Finset.mul_sum] at hlen
  nlinarith [mul_le_mul_of_nonneg_left hlen hB.le]

end Littlewood
