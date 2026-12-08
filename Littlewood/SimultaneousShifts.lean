module

public import Littlewood.SubsetCorrelations
public import Littlewood.RetainedEnergy

@[expose] public section

/-! A single shift tuple works for all pairs and cutoffs. This finite form
of 3.12 can be used with either deterministic or expected pair bounds. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Littlewood

theorem prefixPeak_comm (u v : SpectralVector) : prefixPeak u v = prefixPeak v u := by
  unfold prefixPeak
  congr 1; funext c
  have he : ⟪u,cutVector v c⟫_ℂ = ⟪cutVector u c,v⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]; apply tsum_congr; intro n
    change ⟪u n,if n ≤ c then v n else 0⟫_ℂ = ⟪if n ≤ c then u n else 0,v n⟫_ℂ
    split <;> simp_all
  rw [he,norm_inner_symm]

theorem mixedMass_comm (u v : SpectralVector) : mixedMass u v = mixedMass v u := by
  unfold mixedMass; apply tsum_congr; intro n; rw [mul_comm]

theorem cutVector_pairing (u v : SpectralVector) (m : ℤ) :
    ‖⟪cutVector u m,cutVector v m⟫_ℂ‖^2 ≤ prefixPeak u v := by
  have he : ⟪cutVector u m,cutVector v m⟫_ℂ = ⟪u,cutVector v m⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]; apply tsum_congr; intro n
    change ⟪if n ≤ m then u n else 0,if n ≤ m then v n else 0⟫_ℂ = ⟪u n,if n ≤ m then v n else 0⟫_ℂ
    split <;> simp_all
  rw [he,prefixPeak]; apply le_ciSup (f := fun c : ℤ => ‖⟪u,cutVector v c⟫_ℂ‖^2) _ m
  refine ⟨‖u‖^2*‖v‖^2,fun a ⟨c,hc⟩ => hc.ge.trans ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2).trans
    ((mul_pow ..).le.trans (mul_le_mul_of_nonneg_left (cutVector_norm_le v c) (sq_nonneg _)))

theorem finite_mixed_le (u v : SpectralVector) (X : Finset ℤ) :
    (∑ n ∈ X, (‖u n‖*‖v n‖)^2) ≤ mixedMass u v := by
  simp_rw [mul_pow]
  have h (n : ℤ) := mul_nonneg (sq_nonneg ‖u n‖) (sq_nonneg ‖v n‖)
  have hb (n : ℤ) : ‖u n‖^2*‖v n‖^2 ≤ ‖u‖^2*‖v n‖^2 :=
    mul_le_mul_of_nonneg_right (by simpa using partial_vector_energy u {n}) (sq_nonneg _)
  exact (((vector_energy v).summable.mul_left (‖u‖^2)).of_nonneg_of_le h hb).sum_le_tsum X (fun n _ => h n)

/-- The same sample meets the damping and retained-energy bounds and every
pairwise bound. Uniform expectations e·t and e·t² give explicit losses of
8·card(I)·e after normalization, including when e or card(I) is zero. -/
theorem simultaneous_pair_selection {ι : Type*} (I : Finset ι) {k : ℕ}
    (A : Finset ℤ) (p : Fin k → PMF ℤ) (Y : Fin k → Torus → ℂ) (Q : Fin k → Set Torus)
    (hY : ∀ i, MemLp (Y i) 2 torusHaar) (hs : ∀ i, Function.support (Y i) ⊆ Q i)
    {ε t d e : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : ∀ i y, y ∈ Q i → 1-ε ≤ (shiftTransform (p i) y).re)
    (hb : (4^(k-1)*(2*ε))*(∑ i, ∫ y, ‖Y i y‖^2 ∂torusHaar) ≤ d/4)
    (hW : (shiftProductLaw p).real {h | diffEnergy A (List.ofFn h) ≤ t} ≤ 1/4)
    (u v : ι → (Fin k → ℤ) → SpectralVector)
    (hbound : ∀ r ∈ I, ∃ C : ℝ, ∀ h, ‖u r h‖^2*‖v r h‖^2 ≤ C)
    (hmix : ∀ r ∈ I, (∫ h, mixedMass (u r h) (v r h) ∂shiftProductLaw p) ≤ e*t)
    (hpeak : ∀ r ∈ I, (∫ h, prefixPeak (u r h) (v r h) ∂shiftProductLaw p) ≤ e*t^2) :
    ∃ h, t < diffEnergy A (List.ofFn h) ∧ dampedEnergy Y h ≤ d ∧ ∀ r ∈ I,
      mixedMass (u r h) (v r h) ≤ (8*I.card*e)*t ∧ prefixPeak (u r h) (v r h) ≤ (8*I.card*e)*t^2 := by
  let X r h := mixedMass (u r h) (v r h)
  let P r h := prefixPeak (u r h) (v r h)
  let Z r h := X r h/t+P r h/t^2
  have hX (r h) := mixedMass_bounds (u r h) (v r h)
  have hP (r h) := prefixPeak_bounds (u r h) (v r h)
  have hZ (r h) : 0 ≤ Z r h := add_nonneg (div_nonneg (hX r h).1 ht.le) (div_nonneg (hP r h).1 (sq_nonneg t))
  have hI (r) (hr : r ∈ I) : Integrable (X r) (shiftProductLaw p) ∧ Integrable (P r) (shiftProductLaw p) := by
    obtain ⟨C,hC⟩ := hbound r hr
    constructor
    · exact (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable C
        (ae_of_all _ fun h => (Real.norm_of_nonneg (hX r h).1).le.trans ((hX r h).2.trans (hC h)))).integrable le_rfl
    · exact (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable C
        (ae_of_all _ fun h => (Real.norm_of_nonneg (hP r h).1).le.trans ((hP r h).2.trans (hC h)))).integrable le_rfl
  have hZi (r) (hr : r ∈ I) : Integrable (Z r) (shiftProductLaw p) :=
    ((hI r hr).1.div_const t).add ((hI r hr).2.div_const (t^2))
  have hzmean (r) (hr : r ∈ I) : (∫ h, Z r h ∂shiftProductLaw p) ≤ 2*e := by
    change (∫ h, X r h/t+P r h/t^2 ∂shiftProductLaw p) ≤ _
    rw [integral_add ((hI r hr).1.div_const _) ((hI r hr).2.div_const _),integral_div,integral_div]
    linarith only [(div_le_iff₀ ht).mpr (hmix r hr),(div_le_iff₀ (sq_pos_of_pos ht)).mpr (hpeak r hr)]
  obtain ⟨h,hw,hD,hsmall⟩ := choose_shift_tuple A p Y Q hY hs hd (z := 8*I.card*e) (by positivity) ha hb hW
    (fun h => ∑ r ∈ I, Z r h) (fun h => sum_nonneg fun r _ => hZ r h) (integrable_finsetSum _ hZi) (by
      rw [integral_finsetSum _ hZi]
      apply (sum_le_sum hzmean).trans
      simp only [sum_const,nsmul_eq_mul]; ring_nf; rfl)
  refine ⟨h,hw,hD,?_⟩
  intro r hr
  have hle := (single_le_sum (f := fun r => Z r h) (fun r _ => hZ r h) hr).trans hsmall
  exact ⟨(div_le_iff₀ ht).mp ((le_add_of_nonneg_right (div_nonneg (hP r h).1 (sq_nonneg t))).trans hle),
    (div_le_iff₀ (sq_pos_of_pos ht)).mp ((le_add_of_nonneg_left (div_nonneg (hX r h).1 ht.le)).trans hle)⟩

end Littlewood
