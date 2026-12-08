module

public import Littlewood.RandomPrefixes
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

/-! Telescoping approximate periods and the small-support branch of Lemma
2.19. Count the shifts that carry each support point outside the support. -/
noncomputable section
open Finset Set
open scoped Pointwise
namespace Littlewood

def frequencyTranslate (s : ℤ) (v : SpectralVector) : SpectralVector := by
  let e := Equiv.addRight (-s)
  refine ⟨fun i => v (i-s),memℓp_gen' (C := ‖v‖^2) ?_⟩
  intro X; norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  simpa [e,Finset.sum_map,sub_eq_add_neg] using partial_vector_energy v (X.map e.toEmbedding)

theorem norm_frequencyTranslate (s : ℤ) (v : SpectralVector) : ‖frequencyTranslate s v‖ = ‖v‖ := by
  have h₁ := (vector_energy (frequencyTranslate s v)).tsum_eq
  change (∑' i : ℤ, ‖v (i-s)‖^2) = _ at h₁
  have h₂ := (Equiv.addRight (-s)).tsum_eq (fun i : ℤ => ‖v i‖^2)
  simpa only [sub_eq_add_neg] using
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₁.symm.trans (h₂.trans (vector_energy v).tsum_eq))

theorem difference_triangle (v : SpectralVector) (s t : ℤ) :
    ‖v-frequencyTranslate (s+t) v‖ ≤ ‖v-frequencyTranslate s v‖+‖v-frequencyTranslate t v‖ := by
  have he : v-frequencyTranslate (s+t) v = (v-frequencyTranslate s v)+frequencyTranslate s (v-frequencyTranslate t v) := by
    ext j; change v j-v (j-(s+t)) = v j-v (j-s)+(v (j-s)-v (j-s-t))
    rw [sub_add_eq_sub_sub]; abel
  rw [he,← norm_frequencyTranslate s (v-frequencyTranslate t v)]
  exact norm_add_le .. 

theorem difference_sumset_bound {S : Finset ℤ} {v : SpectralVector} {D : ℝ}
    (hs : ∀ s ∈ S, ‖v-frequencyTranslate s v‖ ≤ D) (b : ℕ) :
    ∀ x ∈ b • S, ‖v-frequencyTranslate x v‖ ≤ b*D := by
  induction b with
  | zero =>
    intro x hx; have hx' : x = 0 := by simpa using hx
    subst x; have he : frequencyTranslate 0 v = v := by ext j; change v (j-0) = v j; simp
    simp [he]
  | succ b ih =>
    rw [succ_nsmul]; intro x hx; obtain ⟨s,hs',t,ht,rfl⟩ := Finset.mem_add.mp hx
    exact (difference_triangle v s t).trans (by push_cast; linarith only [ih s hs',hs t ht])

private theorem integer_sumset_growth {S : Finset ℤ} (hS : S.Nonempty) (b : ℕ) :
    b*(S.card-1)+1 ≤ (b • S).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨s,hs⟩ := hS
    have hS : S.Nonempty := ⟨s,hs⟩
    have hb : (b • S).Nonempty := ⟨b • s,Finset.nsmul_mem_nsmul hs⟩
    have h := cauchy_davenport_add_of_linearOrder_isAddCancel hb hS
    rw [succ_nsmul,Nat.succ_mul]; have := Finset.card_pos.mpr hS; omega

/-- If at least twice as many shifts as support points are approximate
periods, the squared norm of the vector is at most twice the error budget. -/
theorem many_shifts_energy (v : SpectralVector) (U X : Finset ℤ) (hs : ∀ i ∉ U, v i = 0)
    (hx : X.Nonempty) (hcard : 2*U.card ≤ X.card) {D : ℝ}
    (hperiod : ∀ x ∈ X, ‖v-frequencyTranslate x v‖ ≤ D) : ‖v‖^2 ≤ 2*D^2 := by
  classical
  let E (j x : ℤ) := ‖v j-v (j-x)‖^2
  have hrow (j : ℤ) : X.card*‖v j‖^2 ≤ 2*(∑ x ∈ X, E j x) := by
    let hit := X.filter (fun x => j-x ∈ U)
    let miss := X.filter (fun x => j-x ∉ U)
    have hhit : hit.card ≤ U.card := by
      apply Finset.card_le_card_of_injOn (fun x => j-x) (fun x hx => (Finset.mem_filter.mp hx).2)
      intro x hx y hy he; dsimp at he; omega
    have hcount := X.filter_card_add_filter_neg_card_eq_card (fun x => j-x ∈ U)
    change hit.card+miss.card = X.card at hcount
    have hm : X.card ≤ 2*miss.card := by omega
    have hsum : (miss.card:ℝ)*‖v j‖^2 ≤ ∑ x ∈ X, E j x := by
      calc
        _ = ∑ x ∈ miss, E j x := by
          trans ∑ _x ∈ miss, ‖v j‖^2
          · simp
          · apply Finset.sum_congr rfl; intro x hx
            simp [E,hs (j-x) (mem_filter.mp hx).2]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    have hm' : (X.card:ℝ) ≤ 2*miss.card := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg ‖v j‖),hsum]
  have hcol (x : ℤ) (hx : x ∈ X) : ∑ j ∈ U, E j x ≤ D^2 :=
    (partial_vector_energy (v-frequencyTranslate x v) U).trans (pow_le_pow_left₀ (norm_nonneg _) (hperiod x hx) 2)
  have h₁ := sum_le_sum (fun j (_ : j ∈ U) => hrow j)
  rw [← mul_sum,← mul_sum,sum_comm] at h₁
  have h₂ := sum_le_sum hcol
  simp only [sum_const,nsmul_eq_mul] at h₂
  have he : ‖v‖^2 = ∑ i ∈ U, ‖v i‖^2 := (vector_energy v).tsum_eq.symm.trans
    (tsum_eq_sum (fun i hi => by simp [hs i hi]))
  rw [he]; apply (mul_le_mul_iff_right₀ (show 0 < (X.card:ℝ) by exact_mod_cast card_pos.mpr hx)).mp
  linarith only [h₁,h₂]

/-- Lemma 2.19(ii), with β = 2⌈4α/c⌉²Λ for ct ≥ 2.
The vector may have arbitrary complex entries. -/
theorem small_support_shift_energy {c α Λ t : ℝ} (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (ht : 0 < t) (hscale : 2 ≤ c*t) (v : SpectralVector) (U S : Finset ℤ)
    (hs : ∀ i ∉ U, v i = 0) (hu : (U.card:ℝ) ≤ α*t) (hS : c*t ≤ S.card)
    (hperiod : ∀ s ∈ S, ‖v-frequencyTranslate s v‖^2 ≤ Λ*t) :
    ‖v‖^2 ≤ (2*(⌈4*α/c⌉₊:ℝ)^2*Λ)*t := by
  let b := ⌈4*α/c⌉₊
  have hspos : S.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (S.card:ℝ) by linarith))
  have hb := integer_sumset_growth hspos b
  have hsc : (0:ℕ) < S.card := card_pos.mpr hspos
  have hh : ((S.card-1:ℕ):ℝ) = (S.card:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hg : (b:ℝ)*((S.card:ℝ)-1)+1 ≤ (b • S).card := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hh] using (show ((b*(S.card-1)+1:ℕ):ℝ) ≤ ((b • S).card:ℝ) by exact_mod_cast hb)
  have hbc : 4*α ≤ (b:ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hcard : 2*U.card ≤ (b • S).card := by
    have hsc' : c*t/2 ≤ (S.card:ℝ)-1 := by linarith
    exact_mod_cast (show 2*(U.card:ℝ) ≤ ((b • S).card:ℝ) by nlinarith only [hg,hu,mul_le_mul_of_nonneg_left hsc' (Nat.cast_nonneg b),mul_le_mul_of_nonneg_right hbc ht.le])
  have hX := Finset.card_pos.mp (show 0 < (b • S).card by omega)
  have hper := difference_sumset_bound (D := Real.sqrt (Λ*t)) (fun s h => Real.le_sqrt_of_sq_le (hperiod s h)) b
  have H := many_shifts_energy v U (b • S) hs hX hcard hper
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hΛ ht.le)] at H
  linarith only [H]

/-- The integer-function form. U contains the support, and the energy of a
single difference is summed on U ∪ (U+s), which contains its support. -/
theorem integer_small_support_shift_energy {c α Λ t : ℝ} (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (ht : 0 < t) (hscale : 2 ≤ c*t) (v : ℤ → ℤ) (U S : Finset ℤ) (hs : ∀ i ∉ U, v i = 0)
    (hu : (U.card:ℝ) ≤ α*t) (hS : c*t ≤ S.card)
    (hperiod : ∀ s ∈ S, (∑ j ∈ U ∪ U.image (·+s), ((difference s v j:ℤ):ℝ)^2) ≤ Λ*t) :
    (∑ j ∈ U, (v j:ℝ)^2) ≤ (2*(⌈4*α/c⌉₊:ℝ)^2*Λ)*t := by
  let V := maskVector U (fun i => (v i:ℂ))
  have ev (j : ℤ) : V j = (v j:ℂ) := by
    simp only [V,maskVector_apply]; split
    · rfl
    · next h => simp [hs j h]
  have hv := maskVector_norm U (fun i => (v i:ℂ))
  change ‖V‖^2 = _ at hv
  simp_rw [norm_int_complex_sq] at hv
  rw [← hv]
  apply small_support_shift_energy hc hΛ ht hscale V U S (fun j hj => by simp [ev,hs j hj]) hu hS
  intro s h
  have he (j : ℤ) : ‖(V-frequencyTranslate s V) j‖^2 = ((difference s v j:ℤ):ℝ)^2 := by
    change ‖V j-V (j-s)‖^2 = _
    rw [ev,ev,← Int.cast_sub,norm_int_complex_sq]; rfl
  rw [← (vector_energy _).tsum_eq]; simp_rw [he]
  apply (tsum_eq_sum (s := U ∪ U.image (·+s)) _).le.trans (hperiod s h)
  intro j hj
  have h₁ : j ∉ U := fun hj' => hj (mem_union_left _ hj')
  have h₂ : j-s ∉ U := fun hj' => hj (mem_union_right _ (mem_image.mpr ⟨j-s,hj',by simp⟩))
  simp [difference,hs j h₁,hs (j-s) h₂]

end Littlewood
