module

public import Littlewood.IntegerRuns

@[expose] public section

/-! Sample one position in each length-H block of a q-lattice. Summing
over the H possible offsets controls both error and total variation. -/
noncomputable section
open Finset
namespace Littlewood

def blockPos (q H : ℕ) (x : ℤ) : ℤ := (x/q)%H

theorem blockPos_bounds {H : ℕ} (hH : 0 < H) (q : ℕ) (x : ℤ) :
    0 ≤ blockPos q H x ∧ blockPos q H x < H := by
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

theorem blockPos_add {q : ℕ} (hq : 0 < q) (H : ℕ) (x z : ℤ) :
    blockPos q H (x+z*q) = (blockPos q H x+z)%H := by
  simp [blockPos,Int.add_mul_ediv_right _ _ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne')]

def blockSample (a : Coefficients) (q H : ℕ) (hH : 0 < H) (u : ℤ) : Coefficients :=
  Finsupp.onFinset ((Ico (0:ℤ) H).biUnion (fun j => shiftSet a.support ((j-u)*q)))
    (fun x => a (x+(u-blockPos q H x)*q)) (by
      intro x hx; obtain ⟨hm,hl⟩ := blockPos_bounds hH q x
      apply mem_biUnion.mpr; refine ⟨blockPos q H x,mem_Ico.mpr ⟨hm,hl⟩,(mem_shiftSet ..).mpr ?_⟩
      rw [show x-(blockPos q H x-u)*q = x+(u-blockPos q H x)*q by ring]; exact Finsupp.mem_support_iff.mpr hx)

theorem blockSample_jump (a : Coefficients) {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (u x : ℤ) :
    coeffDiff q (blockSample a q H hH u) x =
      if blockPos q H x = 0 then coeffDiff ((H:ℤ)*q) a (x+u*q) else 0 := by
  have h := blockPos_add hq H x (-1)
  simp only [neg_one_mul,← sub_eq_add_neg,Int.reduceNeg] at h
  obtain ⟨hm,hl⟩ := blockPos_bounds hH q x
  by_cases hz : blockPos q H x = 0
  · have h0 : blockPos q H (x-q) = (H:ℤ)-1 := by
      have hp : (0:ℤ) < H := by exact_mod_cast hH
      rw [h,hz]; change (-1:ℤ) % H = (H:ℤ)-1
      rw [Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [coeffDiff_apply,difference,blockSample,Finsupp.onFinset_apply,hz,h0,if_true,sub_zero]
    congr 2; ring
  · have h0 : blockPos q H (x-q) = blockPos q H x-1 := by
      rw [h]; apply Int.emod_eq_of_lt <;> omega
    simp only [coeffDiff_apply,difference,blockSample,Finsupp.onFinset_apply,h0,if_neg hz]
    rw [show x-q+(u-(blockPos q H x-1))*q = x+(u-blockPos q H x)*q by ring,sub_self]

private theorem sum_injection {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β) (f : α → β)
    (w : β → ℝ) (hw : ∀ y, 0 ≤ w y) (hinj : Set.InjOn f (X : Set α)) (hmem : ∀ x ∈ X, f x ∈ Y) :
    (∑ x ∈ X, w (f x)) ≤ ∑ y ∈ Y, w y := by
  rw [← sum_image hinj]; exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) (fun y _ _ => hw y)

theorem blockSample_total_jumps (a : Coefficients) {q H : ℕ} (hq : 0 < q) (hH : 0 < H) :
    (∑ u ∈ Ico (0:ℤ) H, coeffEnergy (coeffDiff q (blockSample a q H hH u))) ≤ coeffEnergy (coeffDiff ((H:ℤ)*q) a) := by
  classical
  let U := Ico (0:ℤ) H
  let J (u : ℤ) := coeffDiff q (blockSample a q H hH u)
  let g := coeffDiff ((H:ℤ)*q) a
  let X := U.sigma (fun u => (J u).support)
  let f (p : (_ : ℤ) × ℤ) := p.2+p.1*q
  have zero (p : (_ : ℤ) × ℤ) (hp : p ∈ X) : blockPos q H p.2 = 0 := by
    have hn := Finsupp.mem_support_iff.mp (mem_sigma.mp hp).2
    by_contra hz; exact hn (by simp [J,blockSample_jump a hq hH,hz])
  have eq (p : (_ : ℤ) × ℤ) (hp : p ∈ X) : J p.1 p.2 = g (f p) := by
    simp [J,g,f,blockSample_jump a hq hH,zero p hp]
  have pos (p : (_ : ℤ) × ℤ) (hp : p ∈ X) : blockPos q H (f p) = p.1 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_sigma.mp hp).1
    simp [f,blockPos_add hq,zero p hp,Int.emod_eq_of_lt hl hu]
  have inj : Set.InjOn f (X : Set _) := by
    rintro ⟨u,x⟩ hp ⟨v,y⟩ hp' h
    have hh := (pos _ hp).symm.trans ((congrArg (blockPos q H) h).trans (pos _ hp'))
    dsimp at hh; subst v; change x+u*q = y+u*q at h; have := add_right_cancel h; subst y; rfl
  have h := sum_injection X g.support f (fun y => (g y:ℝ)^2) (fun _ => sq_nonneg _) inj
    (fun p hp => Finsupp.mem_support_iff.mpr ((eq p hp) ▸ Finsupp.mem_support_iff.mp (mem_sigma.mp hp).2))
  change (∑ u ∈ U, ∑ x ∈ (J u).support, ((J u x:ℤ):ℝ)^2) ≤ _
  rw [sum_sigma']; exact (sum_congr rfl (fun p hp => by rw [eq p hp])).le.trans h

theorem blockSample_total_error (a : Coefficients) {q H : ℕ} (hH : 0 < H) :
    (∑ u ∈ Ico (0:ℤ) H, coeffEnergy (a-blockSample a q H hH u)) ≤
      ∑ z ∈ Icc (-(H:ℤ)) H, coeffEnergy (coeffDiff (z*q) a) := by
  classical
  let U := Ico (0:ℤ) H
  let J (u : ℤ) := a-blockSample a q H hH u
  let g (z : ℤ) := coeffDiff (z*q) a
  let X := U.sigma (fun u => (J u).support)
  let Y := (Icc (-(H:ℤ)) H).sigma (fun z => (g z).support)
  let f (p : (_ : ℤ) × ℤ) : (_ : ℤ) × ℤ := ⟨blockPos q H p.2-p.1,p.2⟩
  have eq (p : (_ : ℤ) × ℤ) : J p.1 p.2 = g (f p).1 (f p).2 := by
    simp only [J,g,f,Finsupp.sub_apply,blockSample,Finsupp.onFinset_apply,coeffDiff_apply,difference]
    congr 2; ring
  have inj : Set.InjOn f (X : Set _) := by
    rintro ⟨u,x⟩ hp ⟨v,y⟩ hp' hh
    have h₁ := congrArg Sigma.fst hh
    have h₂ := congrArg (fun p : (_ : ℤ) × ℤ => p.2) hh
    change x = y at h₂; subst y; change blockPos q H x-u = blockPos q H x-v at h₁
    have : u = v := by omega
    subst v; rfl
  have h := sum_injection X Y f (fun p => ((g p.1 p.2:ℤ):ℝ)^2) (fun _ => sq_nonneg _) inj (by
    intro p hp; obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_sigma.mp hp).1
    have hpos := blockPos_bounds hH q p.2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,Finsupp.mem_support_iff.mpr ((eq p) ▸ Finsupp.mem_support_iff.mp (mem_sigma.mp hp).2)⟩)
  change (∑ u ∈ U, ∑ x ∈ (J u).support, ((J u x:ℤ):ℝ)^2) ≤ ∑ z ∈ _, ∑ x ∈ (g z).support, ((g z x:ℤ):ℝ)^2
  rw [sum_sigma',sum_sigma']; exact (sum_congr rfl (fun p _ => by rw [eq p])).le.trans h

end Littlewood
