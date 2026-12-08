module

public import Littlewood.SpectralVectors
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

/-! Discretizing all integer half-lines by increments of the energy of a
fixed frequency vector, as in Lemma 3.12. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Littlewood

def cutVector (v : SpectralVector) (m : ℤ) : SpectralVector := by
  refine ⟨fun n => if n ≤ m then v n else 0,memℓp_gen' (C := ‖v‖^2) ?_⟩
  intro X
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply le_trans _ (partial_vector_energy v X)
  exact sum_le_sum fun n _ => by split <;> simp [sq_nonneg]

theorem vector_energy (v : SpectralVector) : HasSum (fun n => ‖v n‖^2) (‖v‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) v

theorem cutVector_norm_le (v : SpectralVector) (m : ℤ) : ‖cutVector v m‖^2 ≤ ‖v‖^2 := by
  rw [← (vector_energy (cutVector v m)).tsum_eq,← (vector_energy v).tsum_eq]
  apply (vector_energy _).summable.tsum_le_tsum _ (vector_energy _).summable
  intro n; change ‖if n ≤ m then v n else 0‖^2 ≤ ‖v n‖^2
  split <;> simp [sq_nonneg]

theorem cutVector_increment (v : SpectralVector) {m n : ℤ} (hmn : m ≤ n) :
    ‖cutVector v n-cutVector v m‖^2 = ‖cutVector v n‖^2-‖cutVector v m‖^2 := by
  have e (i : ℤ) : ‖(cutVector v n-cutVector v m) i‖^2+‖cutVector v m i‖^2 = ‖cutVector v n i‖^2 := by
    change ‖(if i ≤ n then v i else 0)-(if i ≤ m then v i else 0)‖^2 +
      ‖if i ≤ m then v i else 0‖^2 = ‖if i ≤ n then v i else 0‖^2
    by_cases h : i ≤ m
    · simp [h,h.trans hmn]
    · by_cases h' : i ≤ n <;> simp [h,h']
  have H := (vector_energy (cutVector v n-cutVector v m)).add (vector_energy (cutVector v m))
  simp_rw [e] at H
  linarith only [H.unique (vector_energy (cutVector v n))]

theorem prefix_energy_net (v : SpectralVector) {η : ℝ} (hη : 0 < η) :
    ∃ R : Finset ℤ, R.card ≤ ⌊‖v‖^2/η⌋₊+1 ∧
      ∀ m : ℤ, ∃ r ∈ R, ‖cutVector v m-cutVector v r‖^2 ≤ η := by
  classical
  let E (m : ℤ) := ‖cutVector v m‖^2
  let b (m : ℤ) := ⌊E m/η⌋₊
  let rep (j : ℕ) := if h : ∃ m, b m = j then Classical.choose h else 0
  have hr (m : ℤ) : b (rep (b m)) = b m := by
    simp only [rep,dif_pos (show ∃ n, b n = b m from ⟨m,rfl⟩)]
    exact Classical.choose_spec (show ∃ n, b n = b m from ⟨m,rfl⟩)
  let N := ⌊‖v‖^2/η⌋₊+1
  refine ⟨(range N).image rep,card_image_le.trans (by simp [N]),?_⟩
  intro m
  refine ⟨rep (b m),mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_le_floor (div_le_div_of_nonneg_right (cutVector_norm_le v m) hη.le)))),?_⟩
  have hd (i j : ℤ) (hij : b i = b j) : E i-E j ≤ η := by
    have h₁ : E i/η < (b j:ℝ)+1 := hij ▸ Nat.lt_floor_add_one (E i/η)
    have h₂ : (b j:ℝ) ≤ E j/η := Nat.floor_le (div_nonneg (sq_nonneg _) hη.le)
    have h := (div_le_iff₀ hη).mp (show (E i-E j)/η ≤ 1 by rw [sub_div]; linarith)
    linarith
  rcases le_total (rep (b m)) m with h | h
  · rw [cutVector_increment v h]; exact hd _ _ (hr _).symm
  · rw [norm_sub_rev,cutVector_increment v h]; exact hd _ _ (hr _)

/-- From the fixed-cutoff second moments to the expected supremum.
The representative half-lines depend only on v and η. -/
theorem expected_prefix_sup (p : PMF ℤ) (u : ℤ → SpectralVector) (v : SpectralVector)
    {A B η : ℝ} (hA : ∀ h, ‖u h‖^2 ≤ A) (hB : 0 ≤ B) (hη : 0 < η)
    (hfixed : ∀ m, (∫ h, ‖⟪u h,cutVector v m⟫_ℂ‖^2 ∂p.toMeasure) ≤ B) :
    (∫ h, ⨆ m : ℤ, ‖⟪u h,cutVector v m⟫_ℂ‖^2 ∂p.toMeasure) ≤
      2*((⌊‖v‖^2/η⌋₊:ℝ)+1)*B+2*A*η := by
  classical
  obtain ⟨R,hcard,hnet⟩ := prefix_energy_net v hη
  let z (h m : ℤ) := ‖⟪u h,cutVector v m⟫_ℂ‖^2
  have hb (h m) : z h m ≤ A*‖v‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2).trans
    rw [mul_pow]
    exact mul_le_mul (hA h) (cutVector_norm_le v m) (sq_nonneg _) ((sq_nonneg _).trans (hA h))
  have hi (m) : Integrable (fun h => z h m) p.toMeasure := by
    apply (MemLp.of_bound (p := 1) (measurable_of_countable _).aestronglyMeasurable (A*‖v‖^2) ?_).integrable le_rfl
    exact ae_of_all _ fun h => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hb h m)
  let Z (h : ℤ) := ∑ r ∈ R, z h r
  have hZ : Integrable Z p.toMeasure := integrable_finsetSum _ (fun r _ => hi r)
  have H (h m : ℤ) : z h m ≤ 2*Z h+2*A*η := by
    obtain ⟨r,hr,he⟩ := hnet m
    let d := cutVector v m-cutVector v r
    have hdist : ‖⟪u h,d⟫_ℂ‖^2 ≤ A*η := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2).trans
      rw [mul_pow]; exact mul_le_mul (hA h) he (sq_nonneg _) ((sq_nonneg _).trans (hA h))
    have hsum : z h r ≤ Z h := single_le_sum (f := z h) (fun i _ => sq_nonneg _) hr
    have e : ⟪u h,cutVector v m⟫_ℂ = ⟪u h,cutVector v r⟫_ℂ+⟪u h,d⟫_ℂ := by
      rw [← inner_add_right]; congr 1; dsimp [d]; abel
    have hnorm := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ⟪u h,cutVector v r⟫_ℂ ⟪u h,d⟫_ℂ) 2)
    dsimp only [z] at hsum ⊢
    rw [e]
    nlinarith only [hnorm,hsum,hdist,sq_nonneg (‖⟪u h,cutVector v r⟫_ℂ‖-‖⟪u h,d⟫_ℂ‖)]
  have hpos (h : ℤ) : 0 ≤ ⨆ m, z h m :=
    (sq_nonneg _).trans (le_ciSup (f := z h) ⟨_,fun _ ⟨m,hm⟩ => hm ▸ hb h m⟩ (0:ℤ))
  apply (integral_mono_of_nonneg (ae_of_all _ hpos) ((hZ.const_mul 2).add (integrable_const (2*A*η)))
    (ae_of_all _ fun h => ciSup_le (H h))).trans
  change (∫ h, 2*Z h+2*A*η ∂p.toMeasure) ≤ _
  rw [integral_add (hZ.const_mul 2) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,
    show (∫ h, Z h ∂p.toMeasure) = ∑ r ∈ R, ∫ h, z h r ∂p.toMeasure from integral_finsetSum _ (fun r _ => hi r)]
  have hsum := sum_le_sum (s := R) (fun m _ => hfixed m)
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hcard' : (R.card:ℝ) ≤ (⌊‖v‖^2/η⌋₊:ℝ)+1 := by exact_mod_cast hcard
  linarith only [hsum,mul_le_mul_of_nonneg_right hcard' hB]

end Littlewood
