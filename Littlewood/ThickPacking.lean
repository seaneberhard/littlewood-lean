module

public import Littlewood.LocalApproximation

@[expose] public section

/-! Thick arithmetic progressions and maximal energy extraction (Lemma 3.7).
The head of a packing is its most recently extracted progression. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood

structure ThickProgression where
  radius : ℝ
  radius_pos : 0 < radius
  steps : List (Torus × ℕ)

namespace ThickProgression

def offsets : List (Torus × ℕ) → Finset Torus
  | [] => {0}
  | (θ,L)::steps =>
      ((Finset.Icc (-(L:ℤ)) (L:ℤ)).image (fun i => i • θ)) + offsets steps

def carrier (Q : ThickProgression) : Set Torus :=
  ((fun x : ℝ => (x:Torus)) '' Icc (-Q.radius) Q.radius) + (offsets Q.steps : Set Torus)

theorem compact_carrier (Q : ThickProgression) : IsCompact Q.carrier :=
  (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).add (offsets Q.steps).finite_toSet.isCompact

def controlled (Q : ThickProgression) (J : ℕ) (t : ℝ) : Prop :=
  Q.steps.length ≤ J ∧ t*torusHaar.real Q.carrier ≤ J

theorem controlled_mono {Q : ThickProgression} {i j : ℕ} {t : ℝ} (h : Q.controlled i t) (hij : i ≤ j) :
    Q.controlled j t := ⟨h.1.trans hij,h.2.trans (by exact_mod_cast hij)⟩

end ThickProgression

def covered : List ThickProgression → Set Torus
  | [] => ∅
  | Q::qs => Q.carrier ∪ covered qs

theorem covered_measurable (qs : List ThickProgression) : MeasurableSet (covered qs) := by
  induction qs with
  | nil => exact MeasurableSet.empty
  | cons q qs ih => exact q.compact_carrier.measurableSet.union ih

def partEnergy (Y : Torus → ℂ) (S : Set Torus) : ℝ := ∫ x in S, ‖Y x‖^2 ∂torusHaar

def EnergyPacking (Y : Torus → ℂ) (t κ : ℝ) (J : ℕ) : List ThickProgression → Prop
  | [] => True
  | Q::qs => Q.controlled J t ∧ κ*t ≤ partEnergy Y (Q.carrier \ covered qs) ∧ EnergyPacking Y t κ J qs

theorem EnergyPacking.mono {Y : Torus → ℂ} {t κ : ℝ} {i j : ℕ} (hij : i ≤ j) {qs : List ThickProgression}
    (h : EnergyPacking Y t κ i qs) : EnergyPacking Y t κ j qs := by
  induction qs with
  | nil => trivial
  | cons q qs ih => exact ⟨ThickProgression.controlled_mono h.1 hij,h.2.1,ih h.2.2⟩

theorem EnergyPacking.energy_bound {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) {t κ : ℝ} {J : ℕ}
    {qs : List ThickProgression} (h : EnergyPacking Y t κ J qs) :
    qs.length*(κ*t) ≤ partEnergy Y (covered qs) := by
  have hi := hY.integrable_norm_pow (p := 2) (by decide)
  induction qs with
  | nil => simp [covered,partEnergy]
  | cons q qs ih =>
    have heq : covered (q::qs) = (q.carrier \ covered qs) ∪ covered qs := by
      change q.carrier ∪ covered qs = _; ext x; simp
    rw [heq,partEnergy,setIntegral_union (Set.disjoint_sdiff_left)
      (covered_measurable qs) hi.integrableOn hi.integrableOn]
    have h₁ := h.2.1
    have h₂ := ih h.2.2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    unfold partEnergy at h₁ h₂; linarith

/-- A single subsequence and a maximal list length suffice for every future
fixed bound on rank and rescaled volume. The eventual inequality is uniform in
all progressions satisfying that bound, so it persists on further subsequences. -/
theorem maximal_energy_packing (Y : ℕ → Torus → ℂ) (t : ℕ → ℝ) {κ M : ℝ}
    (hκ : 0 < κ) (ht : ∀ n, 0 < t n) (hY : ∀ n, MemLp (Y n) 2 torusHaar)
    (hM : ∀ n, (∫ x, ‖Y n x‖^2 ∂torusHaar) ≤ M*t n) :
    ∃ (σ : ℕ → ℕ) (k J : ℕ) (qs : ℕ → List ThickProgression), StrictMono σ ∧ (k:ℝ) ≤ M/κ ∧
      (∀ n, (qs n).length = k ∧ EnergyPacking (Y (σ n)) (t (σ n)) κ J (qs n)) ∧
      ∀ j : ℕ, ∀ᶠ n in atTop, ∀ Q : ThickProgression, Q.controlled j (t (σ n)) →
        partEnergy (Y (σ n)) (Q.carrier \ covered (qs n)) < κ*t (σ n) := by
  classical
  let possible (k : ℕ) := ∃ J : ℕ, ∃ᶠ n in atTop, ∃ qs : List ThickProgression,
    qs.length = k ∧ EnergyPacking (Y n) (t n) κ J qs
  have bound {k : ℕ} (hk : possible k) : (k:ℝ) ≤ M/κ := by
    obtain ⟨J,hJ⟩ := hk
    obtain ⟨n,qs,hq,hen⟩ := hJ.exists
    have h := (hen.energy_bound (hY n)).trans ((setIntegral_le_integral
      ((hY n).integrable_norm_pow (p := 2) (by decide)) (ae_of_all _ fun _ => sq_nonneg _)).trans (hM n))
    rw [hq,← mul_assoc] at h
    exact (le_div_iff₀ hκ).mpr ((mul_le_mul_iff_left₀ (ht n)).mp h)
  let K := ⌈M/κ⌉₊
  let T := (Finset.range (K+1)).filter possible
  have memT {k : ℕ} (h : possible k) : k ∈ T := by
    have hceil : (k:ℝ) ≤ K := (bound h).trans (Nat.le_ceil _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast (show k < K+1 from Nat.lt_succ_of_le (by exact_mod_cast hceil))),h⟩
  have hzero : possible 0 := ⟨0, (Filter.Eventually.of_forall fun _ => ⟨[],rfl,trivial⟩).frequently⟩
  let k := T.max' ⟨0,memT hzero⟩
  have hk : possible k := (Finset.mem_filter.mp (T.max'_mem _)).2
  obtain ⟨J,hJ⟩ := hk
  obtain ⟨σ,hσ,hex⟩ := extraction_of_frequently_atTop hJ
  choose qs hlen hpack using hex
  refine ⟨σ,k,J,qs,hσ,bound ⟨J,hJ⟩,fun n => ⟨hlen n,hpack n⟩,?_⟩
  intro j
  by_contra hf
  rw [not_eventually] at hf
  have hp : possible (k+1) := by
    refine ⟨max J j,hσ.tendsto_atTop.frequently ?_⟩
    apply hf.mono; intro n hn
    push_neg at hn
    obtain ⟨q,hq,he⟩ := hn
    exact ⟨q::qs n,by simp [hlen n],ThickProgression.controlled_mono hq (le_max_right ..),he,(hpack n).mono (le_max_left ..)⟩
  have hle : k+1 ≤ k := Finset.le_max' _ _ (memT hp)
  omega

end Littlewood
