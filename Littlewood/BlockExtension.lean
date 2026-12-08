module

public import Littlewood.BlockSampling

@[expose] public section

/-! Extend an integer label across each string of exceptional lattice
blocks. Only a right neighbor of an exceptional block can contribute a jump. -/
noncomputable section
open Finset
namespace Littlewood

theorem exists_exit_backward (V : Finset ℤ) (x s : ℤ) (hs : 0 < s) :
    ∃ n : ℕ, n ≤ V.card ∧ x-(n:ℤ)*s ∉ V := by
  by_contra! h
  have b := card_le_card_of_injOn (s := range (V.card+1)) (t := V) (fun i : ℕ => x-(i:ℤ)*s)
    (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))) (fun i _ j _ he => by
      exact_mod_cast (mul_right_cancel₀ hs.ne' (sub_right_inj.mp he)))
  simp at b

def backwardLength (V : Finset ℤ) (x s : ℤ) (hs : 0 < s) :=
  Nat.find (show ∃ n : ℕ, x-(n:ℤ)*s ∉ V from (exists_exit_backward V x s hs).imp (fun _ h => h.2))

def backAnchor (V : Finset ℤ) (x s : ℤ) (hs : 0 < s) := x-(backwardLength V x s hs:ℤ)*s

theorem backAnchor_good (V : Finset ℤ) (x s : ℤ) (hs : 0 < s) : backAnchor V x s hs ∉ V := by
  unfold backAnchor backwardLength; exact Nat.find_spec (p := fun n : ℕ => x-(n:ℤ)*s ∉ V) _

theorem backwardLength_bound (V : Finset ℤ) (x s : ℤ) (hs : 0 < s) : backwardLength V x s hs ≤ V.card := by
  obtain ⟨n,hn,he⟩ := exists_exit_backward V x s hs; exact (Nat.find_min' _ he).trans hn

theorem backAnchor_at_good (V : Finset ℤ) {x s : ℤ} (hs : 0 < s) (hx : x ∉ V) :
    backAnchor V x s hs = x := by
  have h : backwardLength V x s hs = 0 := Nat.le_zero.mp (Nat.find_min' _ (by simpa using hx : x-(0:ℕ)*s ∉ V))
  simp [backAnchor,h]

theorem backAnchor_at_bad (V : Finset ℤ) {x s : ℤ} (hs : 0 < s) (hx : x ∈ V) :
    backAnchor V x s hs = backAnchor V (x-s) s hs := by
  let n := backwardLength V x s hs
  let m := backwardLength V (x-s) s hs
  have hn : x-(n:ℤ)*s ∉ V := backAnchor_good V x s hs
  have hm : x-s-(m:ℤ)*s ∉ V := backAnchor_good V (x-s) s hs
  have hu : n ≤ m+1 := Nat.find_min' _ (by simpa only [Nat.cast_succ,add_mul,one_mul,show x-(m*s+s) = x-s-m*s by ring] using hm)
  have hpos : n ≠ 0 := by intro h; simp [h,hx] at hn
  have ht : x-s-((n-1:ℕ):ℤ)*s ∉ V := by
    rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,sub_mul,one_mul]; convert hn using 2; ring
  have hl : m ≤ n-1 := Nat.find_min' _ ht
  have he : n = m+1 := by omega
  change x-(n:ℤ)*s = x-s-(m:ℤ)*s
  rw [he,Nat.cast_succ]; ring

def blockStart (q H : ℕ) (x : ℤ) := x-blockPos q H x*q

private theorem start_predecessor {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (x : ℤ) :
    blockStart q H (x-q) = if blockPos q H x = 0 then x-(H:ℤ)*q else blockStart q H x := by
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  have hm := Int.emod_nonneg (x/(q:ℤ)) hp.ne'
  have hl := Int.emod_lt_of_pos (x/(q:ℤ)) hp
  change 0 ≤ blockPos q H x at hm; change blockPos q H x < H at hl
  have he := blockPos_add hq H x (-1); simp only [neg_one_mul,← sub_eq_add_neg] at he
  unfold blockStart
  by_cases hb : blockPos q H x = 0
  · rw [if_pos hb,he,hb]; simp only [zero_sub,Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (by omega : 0 ≤ (H:ℤ)-1) (by omega : (H:ℤ)-1 < H)]; ring
  · rw [if_neg hb,he,Int.emod_eq_of_lt (by omega) (by omega)]; ring

/-- Labels are supplied on good block starts. Adjacent good block labels
agree, and over a string of exceptional blocks labels change by at most B. -/
theorem extend_block_labels (g : Coefficients) (V : Finset ℤ) {q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (B : ℕ) (adjacent : ∀ x : ℤ, blockPos q H x = 0 → x ∉ V → x-(H:ℤ)*q ∉ V → g x = g (x-(H:ℤ)*q))
    (gap : ∀ x : ℤ, blockPos q H x = 0 → x ∉ V → ∀ n : ℕ, n ≤ V.card+1 → x-(n:ℤ)*(H*q) ∉ V →
      (g x-g (x-(n:ℤ)*(H*q))).natAbs ≤ B) :
    ∃ P : ProgressionSum, P.length ≤ B*V.card ∧ (∀ p ∈ P, p.progression.step = q) ∧
      ∀ x, value P x = g (backAnchor V (blockStart q H x) ((H:ℤ)*q) (by positivity)) := by
  let s := (H:ℤ)*q
  have hs : 0 < s := by dsimp [s]; positivity
  let prev (x : ℤ) := backAnchor V (blockStart q H x) s hs
  let X := (Ico (0:ℤ) H).biUnion (fun j => (range (V.card+1)).biUnion (fun n => shiftSet g.support (j*q+(n:ℤ)*s)))
  let f : Coefficients := Finsupp.onFinset X (fun x => g (prev x)) (by
    intro x hx
    let j := blockPos q H x
    let n := backwardLength V (blockStart q H x) s hs
    have hp : (0:ℤ) < H := by exact_mod_cast hH
    apply mem_biUnion.mpr; refine ⟨j,mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,?_⟩
    apply mem_biUnion.mpr; refine ⟨n,mem_range.mpr (Nat.lt_succ_of_le (backwardLength_bound ..)),(mem_shiftSet ..).mpr ?_⟩
    have he : prev x = x-(j*q+(n:ℤ)*s) := by dsimp only [prev,backAnchor,blockStart,j,n]; ring
    exact Finsupp.mem_support_iff.mpr (he ▸ hx))
  let d := coeffDiff q f
  have val (x : ℤ) : f x = g (prev x) := rfl
  have delta (x : ℤ) : d x = g (prev x)-g (prev (x-q)) := by simp [d,difference,val]
  have atStart (x : ℤ) (hb : blockPos q H x = 0) : d x = g (backAnchor V x s hs) - g (backAnchor V (x-s) s hs) := by
    rw [delta]; dsimp only [prev]; rw [start_predecessor hq hH,if_pos hb,show blockStart q H x = x by simp [blockStart,hb]]
  have jump (x : ℤ) (hx : x ∈ d.support) :
      blockPos q H x = 0 ∧ x ∉ V ∧ x-s ∈ V := by
    have hn := Finsupp.mem_support_iff.mp hx
    by_cases hb : blockPos q H x = 0
    · rw [atStart x hb] at hn
      by_cases h : x ∈ V
      · exact False.elim (hn (by rw [backAnchor_at_bad V hs h,sub_self]))
      refine ⟨hb,h,Classical.byContradiction (fun h' => hn ?_)⟩
      rw [backAnchor_at_good V hs h,backAnchor_at_good V hs h',adjacent x hb h h']; exact sub_self _
    · exact False.elim (hn (by rw [delta]; simp [prev,start_predecessor hq hH,hb]))
  have hcard : d.support.card ≤ V.card := card_le_card_of_injOn (fun x => x-s) (fun x hx => (jump x hx).2.2) (fun _ _ _ _ h => sub_left_inj.mp h)
  have bound (x : ℤ) (hx : x ∈ d.support) : (d x).natAbs ≤ B := by
    obtain ⟨hb,hx',_⟩ := jump x hx
    let n := backwardLength V (x-s) s hs
    have he : backAnchor V (x-s) s hs = x-((n+1:ℕ):ℤ)*s := by dsimp only [backAnchor,n]; push_cast; ring
    have hgood := backAnchor_good V (x-s) s hs; rw [he] at hgood
    have hm := gap x hb hx' (n+1) (Nat.succ_le_succ (backwardLength_bound ..)) hgood
    rw [atStart x hb,backAnchor_at_good V hs hx',he]; exact hm
  obtain ⟨P,hP,hstep,hval⟩ := integer_run_representation f q hq
  refine ⟨P,?_,hstep,hval⟩
  rw [hP]; have hh := sum_le_sum bound
  exact hh.trans (by simp; simpa [Nat.mul_comm] using Nat.mul_le_mul_right B hcard)

end Littlewood
