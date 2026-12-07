import Littlewood.CyclicBSG

/-! The prime-cyclic case of Green–Ruzsa's Freiman theorem suffices for
Proposition 2.10. Rank, side lengths, the subgroup and the translation
are explicit. BSG and all torus transference are proved in the imports. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Littlewood

def positiveOffsets {q : ℕ} : List (ZMod q × ℕ) → Finset (ZMod q)
  | [] => {0}
  | (j,L)::s => ((Finset.Icc (0:ℤ) (L:ℤ)).image (fun i => i • j)) + positiveOffsets s

def boxSize {q : ℕ} (s : List (ZMod q × ℕ)) : ℕ := (s.map (fun p => p.2+1)).prod

private theorem boxSize_pos {q : ℕ} (s : List (ZMod q × ℕ)) : 0 < boxSize s := by
  induction s with
  | nil => simp [boxSize]
  | cons p s ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The ordinary small-doubling assertion from Green–Ruzsa, Theorem 1.1,
restricted to prime cyclic ambient groups. A side with parameter L has L+1 points. -/
def PrimeGreenRuzsa : Prop :=
  ∀ K : ℝ, 0 < K → ∃ J : ℕ, ∀ (q : ℕ) (_ : q.Prime) (X : Finset (ZMod q)),
    X.Nonempty → ((X+X).card:ℝ) ≤ K*X.card →
    ∃ (H : AddSubgroup (ZMod q)) (u : ZMod q) (s : List (ZMod q × ℕ)), s.length ≤ J ∧
      (Nat.card H:ℝ)*boxSize s ≤ J*X.card ∧
      ∀ x ∈ X, ∃ h ∈ H, ∃ y ∈ positiveOffsets s, x = h+u+y

private theorem positive_subset {q : ℕ} (s : List (ZMod q × ℕ)) : positiveOffsets s ⊆ cyclicOffsets s := by
  induction s with
  | nil => simp [positiveOffsets,cyclicOffsets]
  | cons p s ih =>
    obtain ⟨j,L⟩ := p
    apply Finset.add_subset_add _ ih
    apply Finset.image_subset_image
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,hi'⟩

private theorem cyclicOffsets_card {q : ℕ} (s : List (ZMod q × ℕ)) :
    (cyclicOffsets s).card ≤ 2^s.length*boxSize s := by
  induction s with
  | nil => simp [cyclicOffsets,boxSize]
  | cons p s ih =>
    obtain ⟨j,L⟩ := p
    apply Finset.card_add_le.trans
    apply (Nat.mul_le_mul (Finset.card_image_le.trans ?_) ih).trans_eq
    · change 2*(L+1)*(2^s.length*boxSize s) = 2^(s.length+1)*((L+1)*boxSize s)
      ring
    · rw [Int.card_Icc]; omega

private theorem symmetric_hull {q : ℕ} (u : ZMod q) (s : List (ZMod q × ℕ)) :
    (∀ y ∈ positiveOffsets s, u+y ∈ cyclicOffsets ((u,1)::s)) ∧
    (cyclicOffsets ((u,1)::s)).card ≤ 4*2^s.length*boxSize s := by
  constructor
  · intro y hy
    apply Finset.add_mem_add _ (positive_subset s hy)
    apply Finset.mem_image.mpr
    exact ⟨(1:ℤ),by decide,one_zsmul _⟩
  · apply (cyclicOffsets_card _).trans_eq
    change 2^(s.length+1)*(2*boxSize s) = _; ring

private theorem remove_prime_subgroup {q : ℕ} (hp : q.Prime) (H : AddSubgroup (ZMod q))
    (h : (Nat.card H:ℝ) < q) : H = ⊥ := by
  haveI : NeZero q := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.card (ZMod q)).Prime := ⟨by simpa [Nat.card_eq_fintype_card,ZMod.card] using hp⟩
  rcases H.eq_bot_or_eq_top_of_prime_card with hbot | htop
  · exact hbot
  · subst H
    have hh := Nat.card_congr (AddSubgroup.topEquiv (G := ZMod q)).toEquiv
    rw [hh,Nat.card_eq_fintype_card,ZMod.card] at h
    exact (lt_irrefl _ h).elim

theorem primeCyclicInverse_of_greenRuzsa (gr : PrimeGreenRuzsa) : PrimeCyclicInverse := by
  intro a Λ ha hΛ
  obtain ⟨c,K,hc,hK,hbsg⟩ := cyclic_bsg_extract ha hΛ
  obtain ⟨J,hgr⟩ := gr K hK
  let B : ℝ := 4*2^J*J*Λ
  let R := max (J+1) ⌈B⌉₊
  refine ⟨c,J*Λ+1,R,hc,?_⟩
  intro t ht ht₀ q hp W hsize henergy
  haveI : NeZero q := ⟨hp.ne_zero⟩
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  let z := (q:ℝ)/t
  have hz : 0 < z := div_pos hq ht₀
  have hwsize : (W.card:ℝ) ≤ Λ*z := by
    apply ((div_le_div_iff_of_pos_right hq).mp ?_)
    simpa [z,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,hq.ne'] using hsize
  have hwenergy : a*z^3 ≤ cyclicEnergy W := by
    apply le_trans _ ((le_div_iff₀ (pow_pos hq 3)).mp henergy)
    dsimp [z]; ring_nf; exact le_rfl
  obtain ⟨X,hX,hcx,hdouble⟩ := hbsg q hp W z hz hwsize hwenergy
  have hX₀ : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hc hz).trans_le hcx))
  obtain ⟨H,u,s,hs,hprod,hmem⟩ := hgr q hp X hX₀ hdouble
  have hXsize := (show (X.card:ℝ) ≤ W.card by exact_mod_cast Finset.card_le_card hX).trans hwsize
  have hprod' := hprod.trans (mul_le_mul_of_nonneg_left hXsize (Nat.cast_nonneg J))
  have hHlt : (Nat.card H:ℝ) < q := by
    have hvol : (1:ℝ) ≤ boxSize s := by exact_mod_cast boxSize_pos s
    apply ((le_mul_of_one_le_right (Nat.cast_nonneg _) hvol).trans hprod').trans_lt
    change (J:ℝ)*(Λ*((q:ℝ)/t)) < q
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ ht₀]
    nlinarith only [mul_lt_mul_of_pos_right (show (J:ℝ)*Λ < t by linarith) hq]
  have hbot := remove_prime_subgroup hp H hHlt
  have hHcard : Nat.card H = 1 := (H.eq_bot_iff_card).mp hbot
  rw [hHcard,Nat.cast_one,one_mul] at hprod'
  let axes := (u,1)::s
  have hsub : X ⊆ W ∩ cyclicOffsets axes := by
    intro x hx
    obtain ⟨h,hh,y,hy,he⟩ := hmem x hx
    have hh₀ : h = 0 := by simpa [hbot] using hh
    exact Finset.mem_inter.mpr ⟨hX hx,by simpa [he,hh₀,axes] using (symmetric_hull u s).1 y hy⟩
  have hvol : ((cyclicOffsets axes).card:ℝ) ≤ B*z := by
    have hsc : ((cyclicOffsets axes).card:ℝ) ≤ 4*(2:ℝ)^s.length*boxSize s := by
      exact_mod_cast (symmetric_hull u s).2
    calc
      _ ≤ _ := hsc
      _ ≤ 4*(2:ℝ)^J*((J:ℝ)*(Λ*z)) := by gcongr; norm_num
      _ = _ := by dsimp [B]; ring
  have hBR : B ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (J+1) ⌈B⌉₊)
  refine ⟨axes, (Nat.succ_le_succ hs).trans (le_max_left ..),?_,?_⟩
  · apply (div_le_iff₀ hq).mpr
    apply hvol.trans ((mul_le_mul_of_nonneg_right hBR hz.le).trans_eq ?_)
    dsimp [z]; ring
  · apply (le_div_iff₀ hq).mpr
    apply le_trans _ (hcx.trans (by exact_mod_cast Finset.card_le_card hsub))
    dsimp [z]; ring_nf; exact le_rfl

/-- Proposition 2.10, conditional solely on the prime-cyclic case of
Green–Ruzsa's classical small-doubling theorem. -/
theorem thickInverse_of_greenRuzsa (gr : PrimeGreenRuzsa) : ThickInverse :=
  thickInverse_of_cyclicInverse (primeCyclicInverse_of_greenRuzsa gr)

end Littlewood
