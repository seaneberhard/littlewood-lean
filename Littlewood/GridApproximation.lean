module

public import Littlewood.GridEnergy

@[expose] public section

/-! Approximation of a measurable set from a fine prime grid, in mass and
in additive energy. The mass estimate also controls every subcollection of cells. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

private theorem overlap_stability {S T : Set Torus} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (x : Torus) : setConv S x ≤ setConv T x+2*torusHaar.real (S \ T) := by
  let bad := S \ T
  let reflect (y : Torus) := x-y
  have hr : MeasurePreserving reflect torusHaar torusHaar := by
    simpa [reflect,Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left torusHaar x).comp (Measure.measurePreserving_neg torusHaar)
  have hsub : {y | y ∈ S ∧ x-y ∈ S} ⊆ {y | y ∈ T ∧ x-y ∈ T} ∪ (bad ∪ reflect ⁻¹' bad) := by
    rintro y ⟨hy,hxy⟩
    by_cases h₁ : y ∈ T <;> by_cases h₂ : x-y ∈ T
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr (Or.inr ⟨hxy,h₂⟩)
    · exact Or.inr (Or.inl ⟨hy,h₁⟩)
    · exact Or.inr (Or.inl ⟨hy,h₁⟩)
  rw [setConv_overlap hS,setConv_overlap hT]
  have h := (measureReal_mono (μ := torusHaar) hsub).trans (measureReal_union_le _ _)
  have hb := measureReal_union_le (μ := torusHaar) bad (reflect ⁻¹' bad)
  rw [hr.measureReal_preimage (hS.diff hT).nullMeasurableSet] at hb
  dsimp only [bad] at *; linarith

theorem additiveEnergy_stability {S T : Set Torus} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    additiveEnergy S ≤ additiveEnergy T+4*torusHaar.real (S \ T) := by
  have hi {U : Set Torus} (hu : MeasurableSet U) : Integrable (fun x => setConv U x^2) torusHaar := by
    simpa only [Real.norm_eq_abs,sq_abs] using (setConv_memLp hu).integrable_norm_pow (p := 2) (by decide)
  have h01 {U : Set Torus} (hu : MeasurableSet U) (x : Torus) : setConv U x ∈ Icc (0:ℝ) 1 := by
    rw [setConv_overlap hu]
    exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  unfold additiveEnergy
  calc
    _ ≤ ∫ x, setConv T x^2+4*torusHaar.real (S \ T) ∂torusHaar := by
      apply integral_mono (hi hS) ((hi hT).add (integrable_const _)); intro x
      have h := overlap_stability hS hT x
      have ha := h01 hS x
      have hb := h01 hT x
      have hs : 0 ≤ setConv S x+setConv T x := add_nonneg ha.1 hb.1
      have hle : setConv S x+setConv T x ≤ 2 := by linarith [ha.2,hb.2]
      change setConv S x^2 ≤ setConv T x^2+4*torusHaar.real (S \ T)
      nlinarith only [mul_le_mul_of_nonneg_right h hs,
        mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*torusHaar.real (S \ T) by positivity)]
    _ = _ := by rw [integral_add (hi hT) (integrable_const _)]; simp

/-- For any prescribed lower bound on the prime, choose cells which cover a
compact core of E and lie in an open neighbourhood of E. -/
theorem prime_grid_approx {E : Set Torus} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ (q : ℕ) (_ : q.Prime) (W : Finset (ZMod q)), N ≤ q ∧
      torusHaar.real (E \ gridSet q W) < δ ∧ torusHaar.real (gridSet q W \ E) < δ := by
  classical
  have he : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨K,hKE,hK,hmiss⟩ := hE.exists_isCompact_diff_lt (μ := torusHaar) (measure_ne_top _ _) he
  obtain ⟨U,hEU,hU,_,hextra⟩ := hE.exists_isOpen_diff_lt (μ := torusHaar) (measure_ne_top _ _) he
  obtain ⟨r,hr,hth⟩ := hK.exists_thickening_subset_open hU (hKE.trans hEU)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max N n)
  haveI : NeZero q := ⟨hprime.ne_zero⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hprime.pos
  have hqr : 1/(q:ℝ) < r := by
    apply (div_lt_iff₀ hp).mpr
    have hqn : (n:ℝ) ≤ q := by exact_mod_cast (le_max_right N n).trans hq
    linarith only [(div_lt_iff₀ hr).mp (hn.trans_le hqn)]
  let W := Finset.univ.filter (fun j : ZMod q => ∃ y ∈ K, gridIndex q y = j)
  have h₁ : K ⊆ gridSet q W := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
  have h₂ : gridSet q W ⊆ U := by
    intro x hx
    obtain ⟨y,hy,heq⟩ := (Finset.mem_filter.mp hx).2
    exact hth (Metric.mem_thickening_iff.mpr ⟨y,hy,(dist_lt_grid_mesh q heq.symm).trans hqr⟩)
  exact ⟨q,hprime,W,(le_max_left N n).trans hq,
    (measureReal_mono (diff_subset_diff_right h₁)).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hmiss),
    (measureReal_mono (diff_subset_diff_left h₂)).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hextra)⟩

end Littlewood
