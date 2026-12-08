module

public import Littlewood.SignedDistance
public import Littlewood.StableWindow
public import Littlewood.ProgressionClasses

@[expose] public section

/-! Replacing one class by its closest signed progression costs one
exception for each changed integer and one for each point of the other
classes. Taking the positive sites yields an ordinary progression. -/
noncomputable section
open Finset Real
open scoped symmDiff
namespace Littlewood

theorem progressionDistance_card (A : Finset ℤ) : progressionDistance A ≤ A.card := by
  let p : AP := ⟨0,1,by decide,0⟩
  have e : p.points=∅ := by simp [p,AP.points]
  have id : A ∆ p.points = A := by ext x; simp [e,Finset.mem_symmDiff]
  simpa only [id] using progressionDistance_le A p

theorem distance_class_cover {ι : Type*} [DecidableEq ι] (A : Finset ℤ) (P : ProgressionSum) (I : Finset ι)
    (Q : ι → ProgressionSum) {w : ι} (hw : w ∈ I)
    (split : ∀ x,∑ i ∈ I,value (Q i) x=value P x) :
    (progressionDistance A:ℤ) ≤ errorEnergy A P+(signedDistance (Q w):ℤ)+
      ∑ i ∈ I.erase w,((activeSupport (Q i)).card:ℤ) := by
  classical
  obtain ⟨p,e,u,he,hu,fit⟩ := signedDistance_attained (Q w)
  obtain ⟨p',pos⟩ := modulated_positive_progression p e u he hu
  let D := activeSupport (Q w) ∪ p.points
  let S := D.filter (fun x => value (Q w) x ≠ p.modulated e u x)
  let V := (I.erase w).biUnion (fun i => activeSupport (Q i))
  have sd : (S.card:ℤ) ≤ signedDistance (Q w) := by
    rw [fit]
    calc
      _ = ∑ x ∈ D, if value (Q w) x ≠ p.modulated e u x then (1:ℤ) else 0 := by rw [← sum_filter]; simp [S]
      _ ≤ _ := by
        apply sum_le_sum; intro x _; split_ifs with h
        · exact Int.add_one_le_iff.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
        · exact sq_nonneg _
  have incl : A ∆ p'.points ⊆ (exceptions A P ∪ S) ∪ V := by
    intro x hx; by_contra! miss
    have hX : x ∉ exceptions A P := fun h => miss (mem_union_left _ (mem_union_left _ h))
    have hS : x ∉ S := fun h => miss (mem_union_left _ (mem_union_right _ h))
    have hV : x ∉ V := fun h => miss (mem_union_right _ h)
    have coincide := not_ne_iff.mp (mt mem_exceptions_iff.mpr hX)
    have win : value (Q w) x=p.modulated e u x := by
      by_cases hd : x ∈ D
      · exact not_ne_iff.mp fun h => hS (mem_filter.mpr ⟨hd,h⟩)
      have z : value (Q w) x=0 := not_ne_iff.mp fun h => hd (mem_union_left _ ((mem_activeSupport ..).mpr h))
      have np : x ∉ p.points := fun h => hd (mem_union_right _ h)
      simp [z,AP.modulated,np]
    have van : ∀ i ∈ I.erase w,value (Q i) x=0 := fun i hi => not_ne_iff.mp fun h =>
      hV (mem_biUnion.mpr ⟨i,hi,(mem_activeSupport ..).mpr h⟩)
    have v := split x
    rw [← sum_erase_add _ _ hw,sum_eq_zero van,zero_add] at v
    have id := coincide.trans (v.symm.trans win)
    rcases mem_symmDiff.mp hx with h|h
    · exact h.2 ((pos x).mpr (id.symm.trans (by simp [indicator,h.1])))
    · have h' := (pos x).mp h.1; simp [indicator,h.2,h'] at id
  have v : V.card ≤ ∑ i ∈ I.erase w,(activeSupport (Q i)).card := card_biUnion_le ..
  have size := (card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) v))
  have bnd : ((A ∆ p'.points).card:ℤ) ≤ (exceptions A P).card+S.card+∑ i ∈ I.erase w,((activeSupport (Q i)).card:ℤ) := by exact_mod_cast size
  have least : (progressionDistance A:ℤ) ≤ (A ∆ p'.points).card := by exact_mod_cast progressionDistance_le A p'
  linarith only [least,bnd,sd,exception_count_le_energy A P]

/-- Each ratio is bounded by the exponential of the sum of all its
nonnegative logarithmic contributions. -/
theorem distance_class_logs {ι : Type*} (I : Finset ι) (n : ι → ℝ) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0<t) (hn : ∀ i ∈ I,0 ≤ n i)
    (cover : r ≤ t+s+∑ i ∈ I,n i) :
    max 0 (log (r/t)) ≤ log ((I.card:ℝ)+2)+max 0 (log (s/t))+∑ i ∈ I,max 0 (log (n i/t)) := by
  classical
  let L := max 0 (log (s/t))+∑ i ∈ I,max 0 (log (n i/t))
  have sum_nn : 0 ≤ ∑ i ∈ I,max 0 (log (n i/t)) := sum_nonneg fun _ _ => le_max_left ..
  have l₀ : 0 ≤ L := add_nonneg (le_max_left ..) sum_nn
  have one := one_le_exp l₀
  have bound (x : ℝ) (hx : 0 ≤ x) (h : log (x/t) ≤ L) : x/t ≤ exp L := by
    rcases hx.eq_or_lt with e|p
    · rw [← e,zero_div]; exact (exp_pos _).le
    exact (log_le_iff_le_exp (div_pos p ht)).mp h
  have s' := bound s hs ((le_max_right ..).trans (le_add_of_nonneg_right sum_nn))
  have row (i : ι) (hi : i ∈ I) : n i/t ≤ exp L := bound _ (hn i hi) ((le_max_right ..).trans
    ((single_le_sum (fun j (_ : j ∈ I) => le_max_left 0 (log (n j/t))) hi).trans (le_add_of_nonneg_left (le_max_left ..))))
  have count := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,← sum_div] at count
  have ratio : r/t ≤ ((I.card:ℝ)+2)*exp L := by
    have h := div_le_div_of_nonneg_right cover ht.le
    rw [add_div,add_div,div_self ht.ne'] at h
    linarith only [h,s',count,one]
  have fac : 1 ≤ (I.card:ℝ)+2 := by linarith only [(Nat.cast_nonneg I.card : (0:ℝ) ≤ I.card)]
  have cap := clippedLog_le (div_nonneg hr ht.le) (one_le_mul_of_one_le_of_one_le fac one) ratio
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at cap
  linarith only [cap,show L=max 0 (log (s/t))+∑ i ∈ I,max 0 (log (n i/t)) from rfl]

end Littlewood
