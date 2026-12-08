module

public import Littlewood.Compression

@[expose] public section

/-! Proposition 2.17. Expand a Boolean function by splitting on one
coordinate. Each monomial is realized by the actual intersection, with
step equal to the lcm of its participating steps. -/
noncomputable section
open Finset
namespace Littlewood

private def monomial {ι : Type*} [DecidableEq ι] (u : Bool × Finset ι) (S : Finset ι) : ℤ :=
  if u.2 ⊆ S then (if u.1 then 1 else -1) else 0

private theorem boolean_expansion {ι : Type*} [DecidableEq ι] (I : Finset ι) (ψ : Finset ι → ℤ) (M : ℕ)
    (hb : ∀ S ⊆ I, (ψ S).natAbs ≤ M) :
    ∃ P : List (Bool × Finset ι), P.length ≤ 3^I.card*M ∧ (∀ u ∈ P, u.2 ⊆ I) ∧
      ∀ S ⊆ I, (P.map (monomial · S)).sum = ψ S := by
  classical
  induction I using Finset.induction_on generalizing ψ with
  | empty =>
    let z := ψ ∅
    let u : Bool × Finset ι := (decide (0 ≤ z),∅)
    refine ⟨List.replicate z.natAbs u,by simpa [z] using hb ∅ (by simp),?_,?_⟩
    · intro v hv; rw [(List.mem_replicate.mp hv).2]
    · intro S hS; have : S = ∅ := Finset.subset_empty.mp hS; subst S
      change _ = z
      by_cases h : 0 ≤ z
      · simp [u,monomial,h,Int.natCast_natAbs,abs_of_nonneg h]
      · simp [u,monomial,h,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h)]
  | @insert i I hi ih =>
    let ψ₁ (S : Finset ι) := ψ (insert i S)
    obtain ⟨P,hP,hp,eP⟩ := ih ψ (fun S hS => hb S (hS.trans (subset_insert ..)))
    obtain ⟨Q,hQ,hq,eQ⟩ := ih ψ₁ (fun S hS => hb _ (insert_subset_insert _ hS))
    let addVar (u : Bool × Finset ι) : Bool × Finset ι := (u.1,insert i u.2)
    let subVar (u : Bool × Finset ι) : Bool × Finset ι := (!u.1,insert i u.2)
    refine ⟨P ++ Q.map addVar ++ P.map subVar,?_,?_,?_⟩
    · simp only [List.length_append,List.length_map,card_insert_of_notMem hi,pow_succ]
      linarith only [hP,hQ]
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · exact (hp _ h).trans (subset_insert ..)
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact insert_subset_insert _ (hq _ hv)
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact insert_subset_insert _ (hp _ hv)
    · intro S hS
      let T := S.erase i
      have hT : T ⊆ I := by
        intro j hj; exact (Finset.mem_insert.mp (hS (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
      have heval (R : List (Bool × Finset ι)) (hR : ∀ u ∈ R, u.2 ⊆ I) :
          R.map (monomial · S) = R.map (monomial · T) := by
        apply List.map_congr_left; intro u hu
        have he : u.2 ⊆ S ↔ u.2 ⊆ T := ⟨fun h j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hR _ hu hj),h hj⟩,
          fun h => h.trans (erase_subset ..)⟩
        simp only [monomial,he]
      have ea (u : Bool × Finset ι) : monomial (addVar u) S = if i ∈ S then monomial u S else 0 := by
        by_cases hs : i ∈ S <;> simp [monomial,addVar,insert_subset_iff,hs]
      have eb (u : Bool × Finset ι) : monomial (subVar u) S = if i ∈ S then -monomial u S else 0 := by
        rcases u with ⟨b,J⟩; cases b <;> by_cases hs : i ∈ S <;> by_cases hJ : J ⊆ S <;>
          simp [monomial,subVar,insert_subset_iff,hs,hJ]
      simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,ea,eb]
      by_cases hs : i ∈ S
      · have negsum (l : List (Bool × Finset ι)) : (l.map (fun u => -monomial u S)).sum = -(l.map (monomial · S)).sum := by
          induction l with
          | nil => simp
          | cons u l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
        simp only [hs,if_true,negsum,heval Q hq,eQ T hT,ψ₁,Finset.insert_erase hs,T]; abel
      · have hSI : S ⊆ I := by intro j hj; exact (mem_insert.mp (hS hj)).resolve_left (fun e => hs (e ▸ hj))
        simpa [hs] using eP S hSI

private theorem intersection_with_anchor {ι : Type*} [DecidableEq ι] (d : ι → AP) (S : Finset ι) (p : AP) :
    ∃ q : AP, q.step = p.step.lcm (S.lcm (fun i => (d i).step)) ∧
      ∀ x, x ∈ q.points ↔ x ∈ p.points ∧ ∀ i ∈ S, x ∈ (d i).points := by
  induction S using Finset.induction_on generalizing p with
  | empty => exact ⟨p,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨r,hr,hrp⟩ := p.exists_intersection (d i)
    obtain ⟨q,hq,hqp⟩ := ih r
    exact ⟨q,by rw [hq,hr,Finset.lcm_insert,Nat.lcm_assoc]; rfl,fun x => by rw [hqp,hrp,Finset.mem_inter]; simp [and_assoc]⟩

def IsIntersectionTerm {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → AP) (t : Term) : Prop :=
  t.progression.points.Nonempty ∧ ∃ S ⊆ I, S.Nonempty ∧ t.progression.step = S.lcm (fun i => (d i).step) ∧
    ∀ x, x ∈ t.progression.points ↔ ∀ i ∈ S, x ∈ (d i).points

/-- Every nonzero intersection is used with its original set and the lcm step,
including the case in which that set consists of just one point. -/
theorem boolean_progression_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → AP)
    (ψ : Finset ι → ℤ) (M : ℕ) (hzero : ψ ∅ = 0) (hb : ∀ S ⊆ I, (ψ S).natAbs ≤ M) :
    ∃ P : ProgressionSum, P.length ≤ 3^I.card*M ∧ (∀ t ∈ P, IsIntersectionTerm I d t) ∧
      ∀ x, value P x = ψ (signature I d x) := by
  classical
  obtain ⟨L,hL,hsub,hrep⟩ := boolean_expansion I ψ M hb
  have eval (u : Bool × Finset ι) (hu : u.2 ⊆ I) : ∃ P : ProgressionSum, P.length ≤ 1 ∧
      (∀ t ∈ P, IsIntersectionTerm I d t) ∧ ∀ x, value P x = monomial u (signature I d x)-monomial u ∅ := by
    rcases u with ⟨b,S⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨[],by simp,by simp,by simp [value,monomial]⟩
    obtain ⟨q,hq,hp⟩ := intersection_with_anchor d (S.erase i) (d i)
    have hl : q.step = S.lcm (fun i => (d i).step) := by
      rw [← insert_erase hi,Finset.lcm_insert]; exact hq
    have he (x : ℤ) : x ∈ q.points ↔ ∀ j ∈ S, x ∈ (d j).points := by
      rw [hp]; constructor
      · rintro ⟨h,h'⟩ j hj; rcases eq_or_ne j i with rfl|hne
        · exact h
        · exact h' _ (mem_erase.mpr ⟨hne,hj⟩)
      · intro h; exact ⟨h _ hi,fun j hj => h j (mem_of_mem_erase hj)⟩
    have hm (x : ℤ) : monomial (b,S) (signature I d x)-monomial (b,S) ∅ =
        (Term.mk b q).value x := by
      have hs : S ⊆ signature I d x ↔ x ∈ q.points :=
        ⟨fun h => (he x).mpr (fun j hj => (mem_filter.mp (h hj)).2),
          fun h j hj => mem_filter.mpr ⟨hu hj,(he x).mp h j hj⟩⟩
      have hn : ¬ S ⊆ ∅ := fun h => Finset.notMem_empty i (h hi)
      by_cases hx : x ∈ q.points <;> simp [monomial,hs,hn,Term.value,indicator,hx]
    by_cases hn : q.points.Nonempty
    · refine ⟨[⟨b,q⟩],by simp,?_,fun x => by simp [value,hm]⟩
      intro t ht; simp only [List.mem_singleton] at ht; subst t
      exact ⟨hn,S,hu,⟨i,hi⟩,hl,he⟩
    · exact ⟨[],by simp,by simp,fun x => by simp [hm,value,Term.value,indicator,Finset.not_nonempty_iff_eq_empty.mp hn]⟩
  have join (R : List (Bool × Finset ι)) (hr : ∀ u ∈ R, u.2 ⊆ I) : ∃ P : ProgressionSum, P.length ≤ R.length ∧
      (∀ t ∈ P, IsIntersectionTerm I d t) ∧ ∀ x, value P x =
        (R.map (monomial · (signature I d x))).sum-(R.map (monomial · ∅)).sum := by
    induction R with
    | nil => exact ⟨[],by simp,by simp,by simp [value]⟩
    | cons u R ih =>
      obtain ⟨P,hP,hp,ep⟩ := eval u (hr _ (by simp))
      obtain ⟨Q,hQ,hq,eq⟩ := ih (fun v hv => hr _ (by simp [hv]))
      refine ⟨P++Q,by simp only [List.length_append,List.length_cons]; omega,?_,?_⟩
      · intro t ht; exact (List.mem_append.mp ht).elim (hp t) (hq t)
      · intro x; simp only [value,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        change value P x+value Q x = _; rw [ep,eq]; ring
  obtain ⟨P,hP,hp,e⟩ := join L hsub
  exact ⟨P,hP.trans hL,hp,fun x => by rw [e,hrep (signature I d x) (Finset.filter_subset ..),hrep _ (empty_subset _),hzero,sub_zero]⟩

end Littlewood
