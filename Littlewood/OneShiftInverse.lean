module

public import Littlewood.WindowRounding
public import Littlewood.RetainedEnergy

@[expose] public section

/-! The one-shift case of the small-differences inverse theorem. The
uniformity in the law comes from the atom bound on its good shifts. -/
noncomputable section
open MeasureTheory Finset
open scoped Pointwise symmDiff
namespace Littlewood

theorem shift_change_card (A : Finset ℤ) (s : ℤ) :
    (A ∆ shiftSet A s).card = 2*(lostPoints A s).card := by
  let T := shiftSet A s
  have e₁ : A \ T = lostPoints A s := by ext; simp [T,lostPoints,mem_shiftSet]
  have e₂ : (T \ A).card = (lostPoints A (-s)).card := by
    apply card_bij' (fun j _ => j-s) (fun j _ => j+s)
    · intro j hj; obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨(mem_shiftSet ..).mp h₁,by simpa using h₂⟩
    · intro j hj; obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨(mem_shiftSet ..).mpr (by simpa using h₁),by simpa using h₂⟩
    · intro; simp
    · intro; simp
  change ((A \ T) ∪ (T \ A)).card = _
  rw [card_union_of_disjoint (disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)),e₁,e₂,lostPoints_neg]; omega

theorem iterated_shift_change {A : Finset ℤ} {S : Set ℤ} {t : ℝ}
    (hs : ∀ s ∈ S, shiftEnergy (indicator A) A s ≤ t) (k : ℕ) :
    ∀ x ∈ k • (S-S), ((A ∆ shiftSet A x).card:ℝ) ≤ (4*k)*t := by
  have bound (s : ℤ) (h : s ∈ S) : ((lostPoints A s).card:ℝ) ≤ t := by
    apply le_trans _ (hs s h)
    exact lostPoints_le_difference (fun j => by by_cases hj : j ∈ A <;> simp [indicator,hj]) s
  have step (x : ℤ) (hx : x ∈ S-S) : ((lostPoints A x).card:ℝ) ≤ 2*t := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hx
    have H := lostPoints_add A a (-b)
    rw [← sub_eq_add_neg,lostPoints_neg] at H
    have H' : ((lostPoints A (a-b)).card:ℝ) ≤ (lostPoints A a).card+((lostPoints A b).card:ℝ) := by exact_mod_cast H
    linarith only [H',bound a ha,bound b hb]
  have iter (j : ℕ) : ∀ x ∈ j • (S-S), ((lostPoints A x).card:ℝ) ≤ j*(2*t) := by
    induction j with
    | zero =>
      intro x hx; have : x = 0 := by simpa using hx
      subst x; have he : lostPoints A 0 = ∅ := by ext j; simp [lostPoints]
      simp [he]
    | succ j ih =>
      rw [succ_nsmul]; intro x hx; obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
      have H : ((lostPoints A (y+z)).card:ℝ) ≤ (lostPoints A y).card+((lostPoints A z).card:ℝ) := by exact_mod_cast lostPoints_add A y z
      push_cast; linarith only [ih y hy,step z hz,H]
  intro x hx; rw [shift_change_card]; push_cast; linarith only [iter k x hx]

theorem errorEnergy_of_indicator {A B : Finset ℤ} {P : ProgressionSum} (hv : ∀ x, value P x = indicator B x) :
    errorEnergy A P = (A ∆ B).card := by
  have pt (x : ℤ) : (indicator A x - value P x)^2 = if x ∈ A ∆ B then 1 else 0 := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hv,indicator,mem_symmDiff,ha,hb]
  have hdom : ∀ x ∈ A ∆ B, x ∈ domain A P := by
    intro x hx
    have hne : indicator A x ≠ value P x := by
      rw [hv]; rcases mem_symmDiff.mp hx with h|h <;> simp [indicator,h.1,h.2]
    exact (mem_filter.mp (mem_exceptions_iff.mpr hne)).1
  unfold errorEnergy; simp_rw [pt,← sum_filter]
  have he : (domain A P).filter (· ∈ A ∆ B) = A ∆ B := by ext x; simp; exact hdom x
  rw [he]; simp

theorem dense_shift_witness (p : PMF ℤ) (S : Set ℤ) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hatom : ∀ x, p.toMeasure.real {x} ≤ L/t) (hm : 1/4 ≤ p.toMeasure.real S) :
    ∃ F : Finset ℤ, (F : Set ℤ) ⊆ S ∧ (1/(4*L))*t ≤ F.card := by
  classical
  by_cases hf : S.Finite
  · let F := hf.toFinset
    have he : (⋃ x ∈ F, ({x}:Set ℤ)) = S := by ext x; simp [F]
    have H := measureReal_biUnion_finset_le (μ := p.toMeasure) F (fun x => ({x}:Set ℤ))
    rw [he] at H
    have hu := sum_le_sum (s := F) (fun x _ => hatom x)
    simp only [sum_const,nsmul_eq_mul] at hu
    refine ⟨F,by simp [F],?_⟩
    have hn := (le_div_iff₀ ht).mp (show 1/4 ≤ F.card*L/t by rw [mul_div_assoc]; exact (hm.trans H).trans hu)
    rw [one_div,inv_mul_eq_div]; exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hn])
  · obtain ⟨F,hF,he⟩ := (show S.Infinite from hf).exists_subset_card_eq ⌈(1/(4*L))*t⌉₊
    exact ⟨F,hF,he ▸ Nat.le_ceil _⟩

theorem deterministic_one_shift_inverse {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t →
    ∀ (A : Finset ℤ) (S : Set ℤ), (∃ F : Finset ℤ, (F : Set ℤ) ⊆ S ∧ c*t ≤ F.card) →
    (∀ s ∈ S, shiftEnergy (indicator A) A s ≤ t) →
    ∃ P : ProgressionSum, P.length ≤ C ∧ (errorEnergy A P:ℝ) ≤ C*t := by
  obtain ⟨C₀,_,k,_,_,main⟩ := approximate_periods hc (Λ := 1) zero_lt_one
  let C := ⌈max C₀ (16*(k:ℝ))⌉₊
  have hC₀ : C₀ ≤ C := (le_max_left ..).trans (Nat.le_ceil _)
  have hCk : 16*(k:ℝ) ≤ C := (le_max_right ..).trans (Nat.le_ceil _)
  refine ⟨C,max 8 (2/c),?_⟩
  intro t ht₀ ht A S hsize hper
  have ht₈ := (le_max_left 8 (2/c)).trans ht₀
  have hct := (div_le_iff₀ hc).mp ((le_max_right 8 (2/c)).trans ht₀)
  by_cases hsmall : (A.card:ℝ) ≤ C₀*t
  · exact ⟨[],Nat.zero_le _,by simpa [errorEnergy_nil] using hsmall.trans (mul_le_mul_of_nonneg_right hC₀ ht.le)⟩
  obtain ⟨P,_,_,hmults⟩ := (main t (by linarith) (by linarith) (indicator A) A S
    (fun j => by by_cases hj : j ∈ A <;> simp [indicator,hj]) hsize (by simpa using hper)).1 (lt_of_not_ge hsmall)
  let h := ⌊t/4⌋₊
  have hlow : (h:ℝ) ≤ t/4 := Nat.floor_le (by positivity)
  have hhi : t/4 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : 0 < h := by
    by_contra! hz; have he : h = 0 := by omega
    rw [he,Nat.cast_zero] at hhi; linarith
  have hscale : t ≤ 8*(h:ℝ) := by linarith
  have hu (i : ℕ) (hi : i ≤ 4*h) : ((A ∆ shiftSet A ((i:ℤ)*P.step)).card:ℝ) ≤ (4*k)*t := by
    apply iterated_shift_change hper k
    apply hmults (i:ℤ)
    have hi' : (i:ℝ) ≤ 4*h := by exact_mod_cast hi
    push_cast; rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  obtain ⟨B,T,hT,hE,_,hv⟩ := rounded_window A P.step h P.step_pos hh hu
  refine ⟨T,?_,?_⟩
  · have hk : 0 ≤ 4*(k:ℝ) := by positivity
    have he := mul_le_mul_of_nonneg_left hscale hk
    have hpos : 0 < 2*(h:ℝ) := by exact_mod_cast (show 0 < 2*h by omega)
    have hlen : (T.length:ℝ) ≤ 16*k := by apply le_of_mul_le_mul_right _ hpos; linarith only [hT,he]
    exact_mod_cast hlen.trans hCk
  · rw [errorEnergy_of_indicator hv]; push_cast; exact (by linarith only [hE] : ((A ∆ B).card:ℝ) ≤ (16*k)*t).trans (mul_le_mul_of_nonneg_right hCk ht.le)

theorem smallDifferencesInverse_one : SmallDifferencesInverse 1 := by
  intro L hL
  obtain ⟨C,t₀,hC⟩ := deterministic_one_shift_inverse (c := 1/(4*L)) (by positivity)
  refine ⟨C,t₀,?_⟩
  intro t h₀ ht A p hatom hgood
  let S := {s : ℤ | shiftEnergy (indicator A) A s ≤ t}
  apply hC t h₀ ht A S _ (by intro s hs; exact hs)
  apply dense_shift_witness (p 0) S hL ht (hatom 0)
  have hm : MeasurePreserving (fun h : Fin 1 → ℤ => h 0) (shiftProductLaw p) (p 0).toMeasure :=
    ⟨measurable_pi_apply _,shiftProductLaw_eval p _⟩
  rw [← hm.measureReal_preimage (Set.to_countable S).measurableSet.nullMeasurableSet]
  have he (h : Fin 1 → ℤ) : diffEnergy A (List.ofFn h) = shiftEnergy (indicator A) A (h 0) := by
    simp [List.ofFn_succ,diffEnergy,diffFrequencies,differences,shiftEnergy]
  simpa only [he,Set.preimage_setOf_eq,S] using hgood

theorem smallDifferencesInverse_zero : SmallDifferencesInverse 0 := by
  intro L _; refine ⟨1,0,?_⟩
  intro t _ _ A p _ hprob
  have he (h : Fin 0 → ℤ) : diffEnergy A (List.ofFn h) = (A.card:ℝ) := by
    simp [diffEnergy,diffFrequencies,differences,indicator]
  refine ⟨[],by decide,?_⟩
  rw [errorEnergy_nil]; push_cast; rw [one_mul]
  by_contra! h
  simp_rw [he] at hprob
  norm_num [not_le.mpr h] at hprob

end Littlewood
