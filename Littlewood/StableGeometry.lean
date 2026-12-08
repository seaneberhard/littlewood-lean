module

public import Littlewood.Separation
public import Littlewood.HeavyPartition

@[expose] public section

/-! Assemble the class sums of Lemma 3.10 and the heavy classes of
Definition 3.11 for one sequence. A label in the image of the retraction
represents exactly one class. Unused labels have empty class pieces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise Topology
namespace Littlewood

/-- The common subsequence, class labels, and containing progressions.
All bounds on the class sums hold from the first index of this subsequence. -/
theorem simultaneous_class_geometry {k J : ℕ} (Q : ℕ → Fin k → ThickProgression)
    (t : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (ht : ∀ n, 0 < t n)
    (hQ : ∀ n i, (Q n i).controlled J (t n))
    (hlo : ∀ n i, a ≤ t n * torusHaar.real (Q n i).carrier) :
    ∃ (σ : ℕ → ℕ) (c : Fin k → Fin k) (P : ℕ → Fin k → ThickProgression) (K : ℕ),
      StrictMono σ ∧ (∀ i, c (c i) = c i) ∧
      (∀ n i, (Q (σ n) i).carrier ⊆ (P n (c i)).carrier) ∧
      (∀ n i, (P n i).controlled K (t (σ n)) ∧ a ≤ t (σ n) * torusHaar.real (P n i).carrier) ∧
      ∀ i j, c i ≠ c j → Tendsto
        (fun n => t (σ n) * torusHaar.real ((P n (c i)).carrier + (P n (c j)).carrier)) atTop atTop := by
  classical
  obtain ⟨σ,v,hσ,hv,heq⟩ := finite_volume_classes Q t (fun n => (ht n).le) ha
    (fun i => ⟨J,fun n => hQ n i⟩) (fun i n => hlo n i)
  let s : Setoid (Fin k) := ⟨fun i j => v (i,j) ≠ ⊤,heq⟩
  let c (i : Fin k) := (Quotient.mk s i).out
  have repr (i : Fin k) : Quotient.mk s (c i) = Quotient.mk s i := Quotient.out_eq _
  have idem (i : Fin k) : c (c i) = c i := congrArg Quotient.out (repr i)
  have same (i j : Fin k) : c i = c j ↔ v (i,j) ≠ ⊤ := by
    change _ ↔ s.r i j
    exact ⟨fun h => Quotient.exact ((repr i).symm.trans ((congrArg (Quotient.mk s) h).trans (repr j))),
      fun h => congrArg Quotient.out (Quotient.sound h)⟩
  let q (n : ℕ) := Q (σ n)
  let u (n : ℕ) := t (σ n)
  have pair (i j : Fin k) : ∃ b : ℕ, ∀ᶠ n in atTop, c i = c j →
      u n * torusHaar.real ((q n i).carrier + (q n j).carrier) ≤ b := by
    by_cases h : c i = c j
    · obtain ⟨b,hb,htop⟩ := exists_between (lt_top_iff_ne_top.mpr ((same i j).mp h))
      refine ⟨⌈b.toReal⌉₊,?_⟩
      filter_upwards [(hv i j).eventually_lt_const hb] with n hn _
      apply le_trans _ (Nat.le_ceil _)
      apply (ENNReal.ofReal_le_iff_le_toReal htop.ne).mp
      simpa only [u,q,ENNReal.ofReal_mul (ht _).le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hn.le
    · exact ⟨0,Eventually.of_forall fun _ he => (h he).elim⟩
  choose b hb using pair
  let B := Finset.univ.sup (fun ij : Fin k × Fin k => b ij.1 ij.2)
  have hB (i j : Fin k) : b i j ≤ B := Finset.le_sup (f := fun ij : Fin k × Fin k => b ij.1 ij.2) (Finset.mem_univ (i,j))
  let ids (i : Fin k) := (List.finRange k).filter (fun j => decide (c j = c i ∧ j ≠ i))
  let others (n : ℕ) (i : Fin k) := (ids i).map (q n)
  let P (n : ℕ) (i : Fin k) := ThickProgression.classSum (q n i) (others n i)
  have incl (n : ℕ) (i j : Fin k) (h : c i = c j) : (q n i).carrier ⊆ (P n j).carrier := by
    apply ThickProgression.classSum_contains
    by_cases e : i=j
    · simp [e]
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,by simp [ids,List.mem_finRange,h,e],rfl⟩)
  have bounds (i : Fin k) : ∃ K : ℕ, ∀ᶠ n in atTop, (P n i).controlled K (u n) := by
    apply controlled_class_sum (fun n => q n i) (fun n => others n i) u (J := J) (k := k) (B := B)
      ha (fun n => ht (σ n)) (Eventually.of_forall fun n => ⟨hQ (σ n) i,hlo (σ n) i⟩)
    filter_upwards [eventually_all.mpr (fun j => hb j i)] with n hn
    constructor
    · simpa [others,ids] using List.length_filter_le (fun j : Fin k => decide (c j = c i ∧ j ≠ i)) (List.finRange k)
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have he : c j = c i ∧ j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
      exact ⟨(hQ (σ n) j).1,(hn j he.1).trans (by exact_mod_cast hB j i)⟩
  choose K hK using bounds
  let L := Finset.univ.sup K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr hK)
  let τ (n : ℕ) := n+N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right hij N
  refine ⟨σ ∘ τ,c,fun n => P (τ n),L,hσ.comp hτ,idem,fun n i => incl (τ n) i (c i) (idem i).symm,?_,?_⟩
  · intro n i
    refine ⟨ThickProgression.controlled_mono (hN (τ n) (Nat.le_add_left N n) i) (Finset.le_sup (Finset.mem_univ i)),?_⟩
    exact (hlo (σ (τ n)) i).trans (mul_le_mul_of_nonneg_left (measureReal_mono (incl (τ n) i i rfl)) (ht _).le)
  · intro i j hij
    have hd : v (c i,c j) = ⊤ := by
      apply Classical.byContradiction
      intro hn
      exact hij ((idem i).symm.trans (((same _ _).mpr hn).trans (idem j)))
    have hc := hv (c i) (c j)
    rw [hd] at hc
    have div := cross_diverges_of_members (fun n => q n (c i)) (fun n => q n (c j))
      (fun n => P n (c i)) (fun n => P n (c j)) u (fun n => (ht _).le)
      (fun n => ⟨incl n _ _ rfl,incl n _ _ rfl⟩) hc
    exact div.comp hτ.tendsto_atTop

end Littlewood
