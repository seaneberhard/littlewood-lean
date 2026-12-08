module

public import Littlewood.APSieve
public import Littlewood.Representations

@[expose] public section

/-! A signed short-progression representation for a Boolean cell consisting of
one progression with finitely many progression holes removed. If a hole is sparse,
it need not be split into its individual gaps. -/
noncomputable section
namespace Littlewood

variable {ι : Type*} [DecidableEq ι]

def survivors (d : ι → AP) (I : Finset ι) (p : AP) : Finset ℤ :=
  p.points \ I.biUnion (fun i => (d i).points)

private theorem survivor_short (d : ι → AP) (I : Finset ι) (p : AP) :
    Realized p.length (2^I.card) (indicator (survivors d I p)) := by
  classical
  induction I using Finset.induction_on generalizing p with
  | empty => simpa [survivors] using Realized.single p
  | @insert i I hi ih =>
    obtain ⟨q,_,hq⟩ := p.exists_intersection (d i)
    have hl : q.length ≤ p.length := by
      rw [← q.card_points,← p.card_points,hq]; exact Finset.card_le_card Finset.inter_subset_left
    have hr := (ih p).add (((ih q).mono hl le_rfl).neg)
    have he : (fun x => indicator (survivors d I p) x + -indicator (survivors d I q) x) =
        indicator (survivors d (insert i I) p) := by
      funext x
      by_cases h₁ : x ∈ p.points <;> by_cases h₂ : x ∈ (d i).points <;>
        by_cases h₃ : x ∈ I.biUnion (fun j => (d j).points) <;>
        simp_all only [survivors,indicator,hq,Finset.mem_sdiff,Finset.biUnion_insert,Finset.mem_inter,
          Finset.mem_union, false_and,true_and,and_false,and_true,false_or,true_or,not_true_eq_false,
          not_false_eq_true, if_false,if_true,neg_zero,add_zero,add_neg_cancel]
    rw [he] at hr
    simpa [hi,pow_succ,mul_two] using hr

omit [DecidableEq ι] in
private theorem sparse_length (d : ι → AP) (I : Finset ι) (p : AP) (k n : ℕ)
    (hk : I.card ≤ k) (hn : (survivors d I p).card ≤ n)
    (hs : ∀ i ∈ I, (2*(k+1))*p.step < p.step.lcm (d i).step) :
    p.length ≤ 2*(n+k+1) := by
  classical
  let U := I.biUnion (fun i => p.points ∩ (d i).points)
  have hsub : p.points ⊆ survivors d I p ∪ U := by
    intro x hx
    by_cases hb : x ∈ I.biUnion (fun i => (d i).points)
    · obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hh⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hb⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [p.card_points] at hcount
  have hu := Finset.card_biUnion_le (s := I) (t := fun i => p.points ∩ (d i).points)
  let L : ℝ := 2*((k:ℝ)+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have had (i) (hi : i ∈ I) : ((p.points ∩ (d i).points).card : ℝ) ≤ p.length/L+1 :=
    sparse_intersection p (d i) hL (by dsimp [L]; exact_mod_cast hs i hi)
  have huR : (U.card : ℝ) ≤ ∑ i ∈ I, ((p.points ∩ (d i).points).card : ℝ) := by
    exact_mod_cast hu
  have hh := huR.trans (Finset.sum_le_sum had)
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  have hkR : (I.card : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ (p.length:ℝ)/L+1 := by positivity
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hkR hpos)
  have haux : (k:ℝ) * (p.length/L) ≤ p.length/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hL (by norm_num)]
    dsimp [L]; nlinarith [Nat.cast_nonneg (α := ℝ) p.length]
  have hc : (p.length:ℝ) ≤ n+ (U.card:ℝ) := by exact_mod_cast hcount.trans (Nat.add_le_add_right hn _)
  exact_mod_cast (show (p.length:ℝ) ≤ 2*((n:ℝ)+k+1) by linarith)

theorem realize_survivors (d : ι → AP) (k n : ℕ) (I : Finset ι) (p : AP)
    (hk : I.card ≤ k) (hn : (survivors d I p).card ≤ n) :
    Realized (2*(n+k+1)) ((4*(k+1))^I.card) (indicator (survivors d I p)) := by
  classical
  let C := 4*(k+1)
  let N := 2*(n+k+1)
  suffices aux : ∀ b : ℕ, ∀ (I : Finset ι) (p : AP), I.card ≤ b → I.card ≤ k →
      (survivors d I p).card ≤ n → Realized N (C^b) (indicator (survivors d I p)) by
    exact aux I.card I p le_rfl hk hn
  intro b
  induction b with
  | zero =>
    intro I p hb _ hn
    have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
    subst I
    simp [survivors,p.card_points] at hn ⊢
    exact (Realized.single p).mono (by dsimp [N]; omega) le_rfl
  | succ b ih =>
    intro I p hb hk hn
    by_cases hs : ∀ i ∈ I, (2*(k+1))*p.step < p.step.lcm (d i).step
    · exact (survivor_short d I p).mono (sparse_length d I p k n hk hn hs)
        ((Nat.pow_le_pow_left (show 2 ≤ C by dsimp [C]; omega) _).trans
          (pow_le_pow_right₀ (show 1 ≤ C by dsimp [C]; omega) hb))
    push_neg at hs
    obtain ⟨i,hi,hsmall⟩ := hs
    let q := d i
    obtain ⟨m,hm⟩ := Nat.dvd_lcm_left p.step q.step
    have hmpos : 0 < m := by
      have := Nat.lcm_pos p.step_pos q.step_pos
      rw [hm] at this; by_contra! hh; simp [show m = 0 by omega] at this
    have hmmax : m ≤ 2*(k+1) := by
      change p.step.lcm q.step ≤ _ at hsmall
      rw [hm,mul_comm p.step] at hsmall
      exact (Nat.mul_le_mul_right_iff p.step_pos).mp hsmall
    obtain ⟨U,hstep,hsub,hsum⟩ := p.split_classes m hmpos
    have hd (j : Fin m) : q.step ∣ (U j).step := by
      rw [hstep,mul_comm,← hm]; exact Nat.dvd_lcm_right _ _
    choose u v hu hv he using fun j => (U j).remove_dividing q (hd j)
    let J := I.erase i
    have hJ : J.card ≤ b := by dsimp [J]; rw [Finset.card_erase_of_mem hi]; omega
    have hJk : J.card ≤ k := (Finset.card_le_card (Finset.erase_subset _ _)).trans hk
    have hmeme (x : ℤ) : x ∈ I.biUnion (fun z => (d z).points) ↔
        x ∈ q.points ∨ x ∈ J.biUnion (fun z => (d z).points) := by
      have hI : insert i J = I := Finset.insert_erase hi
      conv_lhs => rw [← hI,Finset.biUnion_insert,Finset.mem_union]
    have hcard (j) (r : AP) (hr : r.points ⊆ (U j).points \ q.points) :
        (survivors d J r).card ≤ n := by
      apply (Finset.card_le_card ?_).trans hn
      intro x hx
      obtain ⟨hxr,hxJ⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxU,hxq⟩ := Finset.mem_sdiff.mp (hr hxr)
      exact Finset.mem_sdiff.mpr ⟨hsub j hxU,fun h => ((hmeme x).mp h).elim hxq hxJ⟩
    have hp (j) := (ih J (u j) hJ hJk (hcard j _ (hu j))).add
      (ih J (v j) hJ hJk (hcard j _ (hv j)))
    have htotal := Realized.sum (Finset.univ : Finset (Fin m)) _ (fun j _ => hp j)
    have ee : (fun x => ∑ j : Fin m, (indicator (survivors d J (u j)) x +
        indicator (survivors d J (v j)) x)) = indicator (survivors d I p) := by
      funext x
      by_cases hJx : x ∈ J.biUnion (fun z => (d z).points)
      · have hIx := (hmeme x).mpr (Or.inr hJx)
        simp [survivors,indicator,Finset.mem_sdiff,hJx,hIx]
      · have er (r : AP) : indicator (survivors d J r) x = indicator r.points x := by
          simp [survivors,indicator,Finset.mem_sdiff,hJx]
        simp only [er,he]
        by_cases hq : x ∈ q.points
        · have hI := (hmeme x).mpr (Or.inl hq)
          simp [survivors,indicator,Finset.mem_sdiff,hq,hI]
        · have hI : x ∉ I.biUnion (fun z => (d z).points) := fun h => ((hmeme x).mp h).elim hq hJx
          simpa only [survivors,indicator,Finset.mem_sdiff,not_false_eq_true,hq,hI,and_true] using hsum x
    change Realized N (_ * _) (fun x => ∑ j : Fin m, _) at htotal
    rw [ee] at htotal
    apply htotal.mono le_rfl
    simp only [Finset.card_univ,Fintype.card_fin,pow_succ]
    have hmc : m*2 ≤ C := by dsimp [C]; omega
    nlinarith only [Nat.mul_le_mul_right (C^b) hmc]

end Littlewood
