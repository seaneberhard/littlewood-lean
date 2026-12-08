module

public import Littlewood.GlobalStability
public import Littlewood.DirichletShift

@[expose] public section

/-! The bounded-defect counterexample sequence at the start of the
proof of Theorem 4.1, before passing to a limiting torus. -/
noncomputable section
open Finset Real Filter
open scoped symmDiff Topology
namespace Littlewood

theorem exact_gap_bounded_defects (gr : PrimeGreenRuzsa) :
    ∃ h : ℕ,ExactGap ↔ ∃ ξ : ℝ,0<ξ ∧ ∃ n : ℕ,∀ A : Finset ℤ,n ≤ A.card → ¬IsProgression A →
      (∃ p : AP,p.length ≤ A.card ∧ (A ∆ p.points).card ≤ h) → fourierL1 (interval A.card)+ξ ≤ fourierL1 A := by
  obtain ⟨C,_,stab⟩ := near_minimizer_single_progression gr
  obtain ⟨h,hh⟩ := exists_nat_ge (C*exp (C*1))
  refine ⟨h,?_,?_⟩
  · rintro ⟨ξ,px,n,gap⟩; exact ⟨ξ,px,n,fun A hn np _ => gap A hn np⟩
  · rintro ⟨ξ,px,n,gap⟩
    refine ⟨min ξ 1,lt_min px zero_lt_one,max 1 n,?_⟩; intro A hn np
    by_cases near : fourierL1 A ≤ fourierL1 (interval A.card)+1
    · obtain ⟨p,plen,dist⟩ := stab A 1 (card_pos.mp ((le_max_left ..).trans hn)) zero_le_one near
      exact (add_le_add_right (min_le_left ..) _).trans (gap A ((le_max_right ..).trans hn) np ⟨p,plen,by exact_mod_cast dist.trans hh⟩)
    · exact (add_le_add_right (min_le_right ..) _).trans (le_of_not_ge near)

/-- Fixed numbers of additions and deletions, with a canonical
enumeration of the two disjoint sets of defects at every index. -/
structure DefectSequence (a b : ℕ) where
  sets : ℕ → Finset ℤ
  cores : ℕ → AP
  added : ∀ n,↥(sets n \ (cores n).points : Finset ℤ) ≃ Fin a
  removed : ∀ n,↥((cores n).points \ sets n : Finset ℤ) ≃ Fin b
  large : ∀ n,n ≤ (cores n).length
  short : ∀ n,(cores n).length ≤ (sets n).card
  nonprogression : ∀ n,¬IsProgression (sets n)
  near : ∀ n,fourierL1 (sets n) < fourierL1 (interval (sets n).card)+1/((n:ℝ)+1)

theorem defect_sequence_of_no_gap (gr : PrimeGreenRuzsa) (noGap : ¬ ExactGap) :
    ∃ a b : ℕ,Nonempty (DefectSequence a b) := by
  classical
  obtain ⟨h,red⟩ := exact_gap_bounded_defects gr
  have bad := mt red.mpr noGap
  push_neg at bad
  have run (n : ℕ) := bad (1/((n:ℝ)+1)) (by positivity) (n+h)
  choose A size np fit near using run
  choose p plen err using fit
  let plus (n : ℕ) := A n \ (p n).points
  let minus (n : ℕ) := (p n).points \ A n
  have ax (n : ℕ) : (plus n).card ≤ h := (card_le_card (fun _ hx => mem_symmDiff.mpr (.inl (mem_sdiff.mp hx)) :
    plus n ⊆ A n ∆ (p n).points)).trans (err n)
  have bx (n : ℕ) : (minus n).card ≤ h := (card_le_card (fun _ hx => mem_symmDiff.mpr (.inr (mem_sdiff.mp hx)) :
    minus n ⊆ A n ∆ (p n).points)).trans (err n)
  let pair (n : ℕ) : Fin (h+1) × Fin (h+1) := (⟨_,Nat.lt_succ_of_le (ax n)⟩,⟨_,Nat.lt_succ_of_le (bx n)⟩)
  obtain ⟨z,inf⟩ := Finite.exists_infinite_fiber pair
  let U := pair ⁻¹' ({z} : Set (Fin (h+1) × Fin (h+1)))
  letI := inf
  let φ (n : ℕ) : ℕ := Nat.Subtype.orderIsoOfNat U n
  have mono : StrictMono φ := (Nat.Subtype.orderIsoOfNat U).strictMono
  have eq (n : ℕ) : pair (φ n)=z := (Nat.Subtype.orderIsoOfNat U n).property
  refine ⟨z.1,z.2,⟨⟨fun n => A (φ n),fun n => p (φ n),
    fun n => Finset.equivFinOfCardEq (congrArg (fun v : Fin (h+1) × Fin (h+1) => v.1.val) (eq n)),
    fun n => Finset.equivFinOfCardEq (congrArg (fun v : Fin (h+1) × Fin (h+1) => v.2.val) (eq n)),?_,
    fun n => plen _,fun n => np _,?_⟩⟩⟩
  · intro n; have s := size (φ n); have q := ax (φ n)
    have cover := card_le_card_sdiff_add_card (s := A (φ n)) (t := (p (φ n)).points)
    rw [AP.card_points] at cover
    change (A (φ n) \ (p (φ n)).points).card ≤ h at q
    have le : n ≤ φ n := mono.id_le n
    change n ≤ (p (φ n)).length
    omega
  · intro n; apply (near (φ n)).trans_le; apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast mono.id_le n) _

theorem DefectSequence.length_difference {a b : ℕ} (D : DefectSequence a b) (n : ℕ) :
    ((D.sets n).card:ℤ)-(D.cores n).length=(a:ℤ)-b := by
  have plus : (D.sets n \ (D.cores n).points).card=a := by simpa using Fintype.card_congr (D.added n)
  have minus : ((D.cores n).points \ D.sets n).card=b := by simpa using Fintype.card_congr (D.removed n)
  have x := card_sdiff_add_card (D.sets n) (D.cores n).points
  have y := card_sdiff_add_card (D.cores n).points (D.sets n)
  rw [plus,AP.card_points] at x; rw [minus,union_comm] at y; omega

theorem DefectSequence.interval_shift_tendsto {a b : ℕ} (D : DefectSequence a b) :
    Tendsto (fun n => fourierL1 (interval (D.sets n).card)-fourierL1 (interval (D.cores n).length)) atTop (𝓝 0) := by
  have large : Tendsto (fun n => (D.cores n).length) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono (fun n hn => hn.trans (D.large n))
  apply ((dirichlet_fixed_shift ((a:ℤ)-b)).comp large).congr
  intro n; change fourierL1 (interval _)-_=_
  have eq := D.length_difference n
  rw [show (((D.cores n).length:ℤ)+(a-b)).toNat=(D.sets n).card by omega]

end Littlewood
