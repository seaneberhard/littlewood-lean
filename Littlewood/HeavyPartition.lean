module

public import Littlewood.Extraction
public import Littlewood.HeavyConclusion

@[expose] public section

/-! The disjoint class functions and the stable heavy-class set of
Definition 3.11. Each point belongs to the class of its first covering
progression. The pointwise norm and squared norm identities are exact. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

def firstPatch {k : ℕ} (Q : Fin k → ThickProgression) (i : Fin k) : Set Torus :=
  (Q i).carrier \ ⋃ j : Fin k, ⋃ (_ : j < i), (Q j).carrier

def classPatch {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι) (i : ι) : Set Torus :=
  ⋃ j : Fin k, ⋃ (_ : c j = i), firstPatch Q j

theorem classPatch_measurable {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι) (i : ι) :
    MeasurableSet (classPatch Q c i) := by
  apply MeasurableSet.iUnion; intro j; apply MeasurableSet.iUnion; intro _
  exact (Q j).compact_carrier.measurableSet.diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => (Q a).compact_carrier.measurableSet)

theorem classPatch_subset {k : ℕ} {ι : Type*} {Q : Fin k → ThickProgression} {c : Fin k → ι} {i : ι} {D : Set Torus}
    (h : ∀ j, c j = i → (Q j).carrier ⊆ D) : classPatch Q c i ⊆ D := by
  intro x hx; obtain ⟨j,he,hx⟩ := Set.mem_iUnion₂.mp hx; exact h j he hx.1

private theorem firstPatch_unique {k : ℕ} {Q : Fin k → ThickProgression} {x : Torus} {i j : Fin k}
    (hi : x ∈ firstPatch Q i) (hj : x ∈ firstPatch Q j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.2 (Set.mem_iUnion₂.mpr ⟨i,h,hi.1⟩))
  · exact h
  · exact False.elim (hi.2 (Set.mem_iUnion₂.mpr ⟨j,h,hj.1⟩))

theorem classPatch_disjoint {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι)
    {i j : ι} (h : i ≠ j) : Disjoint (classPatch Q c i) (classPatch Q c j) := by
  apply Set.disjoint_left.mpr; intro x hx hj
  obtain ⟨s,hs,h₁⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨t,ht,h₂⟩ := Set.mem_iUnion₂.mp hj
  exact h (hs.symm.trans ((congrArg c (firstPatch_unique h₁ h₂)).trans ht))

theorem mem_covered_ofFn {k : ℕ} (Q : Fin k → ThickProgression) (x : Torus) :
    x ∈ covered (List.ofFn Q) ↔ ∃ i, x ∈ (Q i).carrier := by
  induction k with
  | zero => simp [covered]
  | succ k ih =>
    rw [List.ofFn_succ,covered,Set.mem_union,ih]; exact (Fin.exists_fin_succ (P := fun i => x ∈ (Q i).carrier)).symm

theorem classPatch_cover {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι) (x : Torus) :
    x ∈ covered (List.ofFn Q) ↔ ∃ i, x ∈ classPatch Q c i := by
  classical
  rw [mem_covered_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    let T := univ.filter (fun j : Fin k => x ∈ (Q j).carrier)
    have hn : T.Nonempty := ⟨i,by simp [T,hi]⟩
    let j := T.min' hn
    have hj : j ∈ T := T.min'_mem hn
    refine ⟨c j,Set.mem_iUnion₂.mpr ⟨j,rfl,(mem_filter.mp hj).2,?_⟩⟩
    rintro h; obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp h
    exact (not_lt_of_ge (T.min'_le t (mem_filter.mpr ⟨mem_univ _,hx⟩))) ht
  · rintro ⟨i,h⟩; obtain ⟨j,_,hx⟩ := Set.mem_iUnion₂.mp h; exact ⟨j,hx.1⟩

def classPiece {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι) (Y : Torus → ℂ) (i : ι) :=
  (classPatch Q c i).indicator Y

/-- Any scalar observable that vanishes at zero splits pointwise. This
includes the functions z ↦ z, norm z and (norm z)^2. -/
theorem classPiece_split {k : ℕ} {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]
    (F : ℂ → G) (hF : F 0 = 0) (Q : Fin k → ThickProgression) (c : Fin k → ι) (Y : Torus → ℂ) (x : Torus) :
    (∑ i, F (classPiece Q c Y i x))+F (remainder (List.ofFn Q) Y x) = F (Y x) := by
  classical
  by_cases h : x ∈ covered (List.ofFn Q)
  · obtain ⟨i,hi⟩ := (classPatch_cover Q c x).mp h; rw [sum_eq_single i]
    · simp [classPiece,remainder,Set.indicator_of_mem hi,h,hF]
    · intro j _ hji
      have hx : x ∉ classPatch Q c j := fun hh => Set.disjoint_left.mp (classPatch_disjoint Q c hji) hh hi
      simp [classPiece,hx,hF]
    · simp
  · have none (i : ι) : x ∉ classPatch Q c i := fun hi => h ((classPatch_cover Q c x).mpr ⟨i,hi⟩)
    simp [classPiece,remainder,h,none,hF]

theorem classPiece_mass_le {k : ℕ} {ι : Type*} [Fintype ι] (Q : Fin k → ThickProgression) (c : Fin k → ι)
    (Y : Torus → ℂ) (hY : Integrable Y torusHaar) :
    (∑ i, ∫ x, ‖classPiece Q c Y i x‖ ∂torusHaar) ≤ ∫ x, ‖Y x‖ ∂torusHaar := by
  have hi (i : ι) : Integrable (fun x => ‖classPiece Q c Y i x‖) torusHaar := (hY.indicator (classPatch_measurable Q c i)).norm
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hY.norm
  intro x; have h := classPiece_split (G := ℝ) (‖·‖) norm_zero Q c Y x
  linarith only [h,norm_nonneg (remainder (List.ofFn Q) Y x)]

/-- Stabilize the actual heavy classes along one subsequence. Their
number is bounded independently of the initial number of classes. -/
theorem stable_heavy_classes {k : ℕ} {ι : Type*} [Fintype ι] (Q : ℕ → Fin k → ThickProgression)
    (c : Fin k → ι) (Y : ℕ → Torus → ℂ) (hY : ∀ n, Integrable (Y n) torusHaar)
    {τ C : ℝ} (hm : ∀ n, (∫ x, ‖Y n x‖ ∂torusHaar) ≤ C) :
    ∃ (σ : ℕ → ℕ) (H : Finset ι), StrictMono σ ∧ (H.card:ℝ)*τ ≤ C ∧
      ∀ n i, i ∈ H ↔ τ ≤ ∫ x, ‖classPiece (Q (σ n)) c (Y (σ n)) i x‖ ∂torusHaar := by
  classical
  let m (n : ℕ) (i : ι) := ∫ x, ‖classPiece (Q n) c (Y n) i x‖ ∂torusHaar
  let E (n : ℕ) := univ.filter (fun i => τ ≤ m n i)
  obtain ⟨H,hInf⟩ := Finite.exists_infinite_fiber E
  letI := hInf
  let A := E ⁻¹' ({H} : Set (Finset ι))
  let σ (n : ℕ) : ℕ := Nat.Subtype.orderIsoOfNat A n
  have eq (n : ℕ) : E (σ n) = H := (Nat.Subtype.orderIsoOfNat A n).property
  have yes (n : ℕ) (i : ι) : i ∈ H ↔ τ ≤ m (σ n) i := by rw [← eq n]; simp [E]
  refine ⟨σ,H,(Nat.Subtype.orderIsoOfNat A).strictMono,?_,yes⟩
  have h := sum_le_sum (s := H) (fun i hi => (yes 0 i).mp hi)
  have allmass := classPiece_mass_le (Q (σ 0)) c (Y (σ 0)) (hY (σ 0))
  have hpart :=  sum_le_sum_of_subset_of_nonneg (s := H) (f := m (σ 0)) (subset_univ H)
    (fun i _ _ => integral_nonneg (fun _ => norm_nonneg _))
  simp only [sum_const,nsmul_eq_mul] at h
  exact ((h.trans hpart).trans allmass).trans (hm _)

theorem classPiece_memLp {k : ℕ} {ι : Type*} (Q : Fin k → ThickProgression) (c : Fin k → ι)
    (Y : Torus → ℂ) (hY : MemLp Y 2 torusHaar) (i : ι) : MemLp (classPiece Q c Y i) 2 torusHaar :=
  hY.indicator (classPatch_measurable Q c i).nullMeasurableSet

theorem classPiece_energy_le {k : ℕ} {ι : Type*} [Fintype ι] (Q : Fin k → ThickProgression) (c : Fin k → ι)
    (Y : Torus → ℂ) (hY : MemLp Y 2 torusHaar) :
    (∑ i, ∫ x, ‖classPiece Q c Y i x‖^2 ∂torusHaar) ≤ ∫ x, ‖Y x‖^2 ∂torusHaar := by
  have hi (i : ι) := (classPiece_memLp Q c Y hY i).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (hY.integrable_norm_pow (p := 2) (by decide))
  intro x; have h := classPiece_split (fun z : ℂ => ‖z‖^2) (by norm_num) Q c Y x
  change (∑ i, ‖classPiece Q c Y i x‖^2) ≤ ‖Y x‖^2
  exact (le_add_of_nonneg_right (sq_nonneg ‖remainder (List.ofFn Q) Y x‖)).trans_eq h

/-- The heavy-count bound depends only on the scale-localization constant
B. Every class omitted from H has mass strictly below the threshold. -/
theorem heavy_classes_at_log_scale {k : ℕ} {ι : Type*} [Fintype ι] (Q : ℕ → Fin k → ThickProgression)
    (c : Fin k → ι) (Y : ℕ → Torus → ℂ) (hY : ∀ n, MemLp (Y n) 2 torusHaar) {l B : ℝ} (hl : 1 < l)
    (hm : ∀ n, (∫ x, ‖Y n x‖ ∂torusHaar) ≤ 40*B*Real.log l) :
    ∃ (σ : ℕ → ℕ) (H : Finset ι), StrictMono σ ∧ (H.card:ℝ) ≤ 2560*Real.pi*B ∧
      ∀ n i, i ∈ H ↔ (1/(64*Real.pi))*Real.log l ≤ ∫ x, ‖classPiece (Q (σ n)) c (Y (σ n)) i x‖ ∂torusHaar := by
  obtain ⟨σ,H,hσ,hH,hmem⟩ := stable_heavy_classes Q c Y (fun n => (hY n).integrable (by norm_num)) (τ := (1/(64*Real.pi))*Real.log l) hm
  refine ⟨σ,H,hσ,?_,hmem⟩
  rw [← mul_assoc] at hH; have hb := (le_of_mul_le_mul_right hH (Real.log_pos hl))
  rw [one_div,← div_eq_mul_inv] at hb
  linarith only [(div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mp hb]

end Littlewood
