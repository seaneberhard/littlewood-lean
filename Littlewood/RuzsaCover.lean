module

public import Littlewood.Classes

@[expose] public section

/-! Quantitative covering and intersection estimates used in Lemma 3.10. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Littlewood

def translateSet (a : Torus) (S : Set Torus) := (fun x => a+x) '' S

private theorem translate_compact (a : Torus) {S : Set Torus} (h : IsCompact S) :
    IsCompact (translateSet a S) := h.image (continuous_const.add continuous_id)

theorem ruzsa_cover (A B : Set Torus) (hB : IsCompact B) (hpos : 0 < torusHaar.real B) :
    ∃ F : Finset Torus, (F:Set Torus) ⊆ A ∧ F.card*torusHaar.real B ≤ torusHaar.real (A+B) ∧
      A ⊆ (F:Set Torus)+(B-B) := by
  classical
  let packs (F : Finset Torus) := (F:Set Torus) ⊆ A ∧ (F:Set Torus).PairwiseDisjoint (fun a => translateSet a B)
  have bound {F : Finset Torus} (h : packs F) : F.card*torusHaar.real B ≤ torusHaar.real (A+B) := by
    have hs : (⋃ a ∈ F, translateSet a B) ⊆ A+B := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := (by simpa only [mem_iUnion,translateSet,mem_image] using hx :
        ∃ a, ∃ _ : a ∈ F, ∃ b ∈ B, a+b = x)
      exact add_mem_add (h.1 ha) hb
    have hm := measureReal_mono (μ := torusHaar) hs
    rw [measureReal_biUnion_finset h.2 (fun a _ => (translate_compact a hB).measurableSet)] at hm
    simpa only [translateSet,ThickProgression.translate_volume,Finset.sum_const,nsmul_eq_mul] using hm
  let K := ⌈torusHaar.real (A+B)/torusHaar.real B⌉₊
  let P (k : ℕ) := ∃ F : Finset Torus, F.card = k ∧ packs F
  let T := (Finset.range (K+1)).filter P
  have memT {k : ℕ} (h : P k) : k ∈ T := by
    obtain ⟨F,rfl,hF⟩ := h
    have h₁ : (F.card:ℝ) ≤ K := ((le_div_iff₀ hpos).mpr (bound hF)).trans (Nat.le_ceil _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h₁)),F,rfl,hF⟩
  have hzero : P 0 := ⟨∅,rfl,by simp [packs]⟩
  let k := T.max' ⟨0,memT hzero⟩
  obtain ⟨F,hk,hF⟩ := (Finset.mem_filter.mp (T.max'_mem ⟨0,memT hzero⟩)).2
  refine ⟨F,hF.1,bound hF,?_⟩
  intro a ha
  by_contra hbad
  have hdis (z : Torus) (hz : z ∈ F) : Disjoint (translateSet a B) (translateSet z B) := by
    apply Set.disjoint_left.mpr; rintro x ⟨b,hb,rfl⟩ ⟨d,hd,e⟩
    change z+d = a+b at e
    exact hbad (mem_add.mpr ⟨z,hz,d-b,sub_mem_sub hd hb,by rw [← add_sub_assoc,e,add_sub_cancel_right]⟩)
  have hbne : B.Nonempty := by
    by_contra hn
    have h₀ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [h₀] at hpos
  have haf : a ∉ F := by
    intro haf
    obtain ⟨y,hy⟩ := hbne
    exact Set.disjoint_left.mp (hdis a haf) (mem_image_of_mem _ hy) (mem_image_of_mem _ hy)
  have hnew : packs (insert a F) := by
    constructor
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · exact hF.1 hz
    · intro z hz w hw hne
      rcases Finset.mem_insert.mp hz with rfl | hz <;> rcases Finset.mem_insert.mp hw with rfl | hw
      · exact False.elim (hne rfl)
      · exact hdis _ hw
      · exact (hdis _ (Finset.mem_of_mem_insert_of_ne hz hne)).symm
      · exact hF.2 hz hw hne
  have hmem := memT (k := k+1) ⟨insert a F,by rw [Finset.card_insert_of_notMem haf,hk],hnew⟩
  exact (Nat.not_succ_le_self k) (Finset.le_max' T _ hmem)

/-- An upper bound independent of the translate. Its denominator is the
untranslated sumset measure; this is the decay estimate in Lemma 3.10. -/
theorem ruzsa_intersection (A B U V : Set Torus) (hA : IsCompact A) (hB : IsCompact B)
    (hU : IsCompact U) (hV : IsCompact V) (θ : Torus) :
    torusHaar.real (A-B)*torusHaar.real (U ∩ translateSet θ V) ≤
      torusHaar.real (A-U)*torusHaar.real (V-B) := by
  let W := U ∩ translateSet θ V
  have hW : IsCompact W := hU.inter_right (translate_compact θ hV).isClosed
  have hτ : (A-translateSet θ B) = translateSet (-θ) (A-B) := by
    ext x; constructor
    · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩; exact ⟨a-b,sub_mem_sub ha hb,by change -θ+(a-b) = a-(θ+b); simp [sub_eq_add_neg,neg_add_rev,add_assoc,add_left_comm,add_comm]⟩
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩; exact ⟨a,ha,θ+b,⟨b,hb,rfl⟩,by change a-(θ+b) = -θ+(a-b); simp [sub_eq_add_neg,neg_add_rev,add_assoc,add_left_comm,add_comm]⟩
  have hleft : A-W ⊆ A-U := by rintro _ ⟨a,ha,w,hw,rfl⟩; exact sub_mem_sub ha hw.1
  have hright : W-translateSet θ B ⊆ V-B := by
    rintro _ ⟨w,hw,_,⟨b,hb,rfl⟩,rfl⟩
    obtain ⟨v,hv,e⟩ := hw.2
    exact ⟨v,hv,b,hb,by rw [← e]; exact (add_sub_add_left_eq_sub v b θ).symm⟩
  have h := torus_ruzsa_triangle hA (translate_compact θ hB) hW
  rw [hτ,translateSet,ThickProgression.translate_volume] at h
  exact h.trans (mul_le_mul (measureReal_mono hleft) (measureReal_mono hright) measureReal_nonneg measureReal_nonneg)

end Littlewood
