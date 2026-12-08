module

public import Littlewood.PartitionCorrelations

@[expose] public section

/-! Expected Fourier correlations of all light class and subset pairs
for the actual partition. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Pointwise
namespace Littlewood.ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

abbrev lightVector {p : ℕ} (n : ℕ) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) :=
  subsetVector (D.piece n a.1) (D.piece_L2 n a.1) a.2 h

def lightIndices (p : ℕ) : Finset (Fin D.k × Finset (Fin p)) :=
  univ.filter fun a => D.c a.1 = a.1 ∧ a.1 ∉ D.heavy

private theorem mean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {e : ℝ} (hX : ∀ x, 0 ≤ X x) (he : ∀ x, X x ≤ e) : (∫ x, X x ∂μ) ≤ e := by
  exact (integral_mono_of_nonneg (ae_of_all _ hX) (integrable_const _) (ae_of_all _ he)).trans_eq (by simp)

/-- Distinct light indices have both expected correlation bounds, also
when their class is the same and only their shift subsets differ. -/
theorem light_pair_decay {p j : ℕ} (b : Fin p → Fin D.k) (hb : ∀ i, b i ∈ D.heavy)
    (laws : ℕ → Fin p → PMF ℤ) (m : ℕ → Fin p → ℕ) (hm : ∀ n i, 0 < m n i ∧ m n i ≤ j)
    (hp : ∀ n i z, (laws n i z).toReal = waveWeight (m n i • (D.P n (b i)).carrier) z)
    (hl : 1 < l) (hB : 0 < B) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    {e : ℝ} (he : 0 < e) (a a' : Fin D.k × Finset (Fin p)) (ha : a ∈ D.lightIndices p)
    (ha' : a' ∈ D.lightIndices p) (hne : a ≠ a') :
    ∀ᶠ n in atTop,
      (∫ h, mixedMass (D.lightVector n a h) (D.lightVector n a' h) ∂shiftProductLaw (laws n)) ≤ e*t (D.σ n) ∧
      (∫ h, prefixPeak (D.lightVector n a h) (D.lightVector n a' h) ∂shiftProductLaw (laws n)) ≤ e*(t (D.σ n))^2 := by
  obtain ⟨i,T⟩ := a
  obtain ⟨i',U⟩ := a'
  have hi := (mem_filter.mp ha).2
  have hi' := (mem_filter.mp ha').2
  by_cases hij : i = i'
  · subst i'
    have hTU : T ≠ U := fun h => hne (h ▸ rfl)
    cases p with
    | zero => exact (hTU (by ext a; exact a.elim0)).elim
    | succ p =>
      have one (T U : Finset (Fin (p+1))) (r : Fin (p+1)) (hr : r ∈ T) (hs : r ∉ U) :
          ∀ᶠ n in atTop,
            (∫ h, mixedMass (D.lightVector n (i,T) h) (D.lightVector n (i,U) h) ∂shiftProductLaw (laws n)) ≤ e*t (D.σ n) ∧
            (∫ h, prefixPeak (D.lightVector n (i,T) h) (D.lightVector n (i,U) h) ∂shiftProductLaw (laws n)) ≤ e*(t (D.σ n))^2 := by
        have hfix := D.heavy_fixed hl (hb r)
        have hd : i ≠ b r := fun h => hi.2 (h ▸ hb r)
        have sep := D.separated i (b r) (by simpa only [hi.1,hfix] using hd)
        rw [hi.1,hfix] at sep
        have hlp : 0 < l := by linarith
        have hlog := Real.log_pos hl
        have hh := subset_correlation_decay laws T U hr hs _ _ _ (fun n => ht (D.σ n))
          (fun n => ⟨D.controlled n i,D.controlled n (b r)⟩) sep (fun n => m n r) (fun n => hm n r)
          (fun n => hp n r) (pow_pos hlp 3) (by positivity : 0 < 40*B*l^3*Real.log l) he
        filter_upwards [hh] with n hn
        exact hn _ (D.piece_L2 n i) (D.piece_support n i)
          (fun x => (D.piece_norm n i x).trans (D.pointwise n x)) (D.piece_energy n i)
      by_cases h : T ⊆ U
      · obtain ⟨r,hr,hs⟩ := Finset.not_subset.mp (fun h' => hTU (Finset.Subset.antisymm h h'))
        filter_upwards [one U T r hr hs] with n hn
        simpa only [mixedMass_comm (D.lightVector n (i,U) _) (D.lightVector n (i,T) _),
          prefixPeak_comm (D.lightVector n (i,U) _) (D.lightVector n (i,T) _)] using hn
      · obtain ⟨r,hr,hs⟩ := Finset.not_subset.mp h
        exact one T U r hr hs
  · filter_upwards [D.distinct_modulations hi.1 hi'.1 hij hl hB ht htop he] with n hn
    exact ⟨mean_le _ _ (fun h => (mixedMass_bounds _ _).1) (fun h => (hn (∑ j ∈ T, h j) (∑ j ∈ U, h j)).1),
      mean_le _ _ (fun h => (prefixPeak_bounds _ _).1) (fun h => (hn (∑ j ∈ T, h j) (∑ j ∈ U, h j)).2)⟩

end Littlewood.ReconstructionPartition
