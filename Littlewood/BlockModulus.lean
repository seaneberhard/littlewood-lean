module

public import Littlewood.ProgressionVariation
public import Littlewood.BlockCover

@[expose] public section

/-! The selected modulus in Lemma 2.20 controls the changes of all
selected progression indicators and makes every unselected one sparse. -/
noncomputable section
open Finset
namespace Littlewood

theorem variation_translate (a : Coefficients) (s : ℤ) :
    coeffVariation (a.embDomain (Equiv.addRight s).toEmbedding) = coeffVariation a := by
  simp only [coeffVariation,Finsupp.support_embDomain,sum_map,Finsupp.embDomain_apply_self]

theorem variation_sum_shifts (a : Coefficients) (s t : ℤ) :
    coeffVariation (coeffDiff (s+t) a) ≤ coeffVariation (coeffDiff s a)+coeffVariation (coeffDiff t a) := by
  let b := coeffDiff t a
  have e : coeffDiff (s+t) a = coeffDiff s a + b.embDomain (Equiv.addRight s).toEmbedding := by
    ext x
    have H := Finsupp.embDomain_apply_self (Equiv.addRight s).toEmbedding b (x-s)
    change b.embDomain _ (x-s+s) = _ at H; rw [sub_add_cancel] at H
    simp [H,b,difference,sub_add_eq_sub_sub]
  rw [e]; exact (coeffVariation_add_le ..).trans_eq (by rw [variation_translate])

theorem variation_multiple (a : Coefficients) (s : ℤ) (m : ℕ) :
    coeffVariation (coeffDiff ((m:ℤ)*s) a) ≤ m*coeffVariation (coeffDiff s a) := by
  induction m with
  | zero =>
    have hz : coeffDiff 0 a = 0 := by ext; simp [difference]
    simp [hz,coeffVariation]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (variation_sum_shifts a _ _).trans (Nat.add_le_add_right ih _)

theorem support_card_le_variation (a : Coefficients) : a.support.card ≤ coeffVariation a := by
  have h := sum_le_sum (s := a.support) (fun x hx => show 1 ≤ (a x).natAbs from Nat.pos_of_ne_zero (fun he => Finsupp.mem_support_iff.mp hx (Int.natAbs_eq_zero.mp he)))
  simpa [coeffVariation] using h

/-- The exceptional change set has bounded cardinality independently of
the progression lengths and of q. Its complement gives exact equality
of all selected indicators at x and x−Q. -/
theorem block_modulus {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → AP) {q : ℕ} (hq : 0 < q)
    (hmin : ∀ i ∈ I, q ≤ (d i).step) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ (E : Finset ι) (Q : ℕ) (J : Finset ℤ), E ⊆ I ∧ Q = q.lcm (E.lcm (fun i => (d i).step)) ∧ q ∣ Q ∧ 0 < Q ∧
      (Q:ℝ) ≤ Λ^I.card*q ∧ J.card ≤ 2*I.card*⌈Λ^I.card⌉₊ ∧
      (∀ i ∈ I, i ∉ E → Λ*Q < (Q.lcm (d i).step:ℕ)) ∧
      ∀ x ∉ J, ∀ i ∈ E, indicator (d i).points x = indicator (d i).points (x-Q) := by
  classical
  obtain ⟨E,hE,hQ,hother⟩ := select_modulus I (fun i => (d i).step) q Λ hΛ
  let Q := q.lcm (E.lcm (fun i => (d i).step))
  let f (i : ι) := termCoeffs ⟨true,d i⟩
  let F (i : ι) := (coeffDiff Q (f i)).support
  let J := E.biUnion F
  let M := ⌈Λ^I.card⌉₊
  have hp : 0 < Q := Nat.lcm_pos hq (by
    apply Nat.pos_of_ne_zero; intro he; obtain ⟨i,_,hz⟩ := Finset.lcm_eq_zero_iff.mp he
    exact (d i).step_pos.ne' hz)
  refine ⟨E,Q,J,hE,rfl,Nat.dvd_lcm_left ..,hp,hQ,?_,hother,?_⟩
  · have lim (i : ι) (hi : i ∈ E) : (F i).card ≤ 2*M := by
      let u := (d i).step
      have hu : 0 < u := (d i).step_pos
      have hd : u ∣ Q := (Finset.dvd_lcm hi).trans (Nat.dvd_lcm_right ..)
      let m := Q/u
      have eq : m*u = Q := Nat.div_mul_cancel hd
      have hmul : (Q:ℝ) ≤ (M:ℝ)*u := by
        exact hQ.trans (mul_le_mul (Nat.le_ceil _) (by exact_mod_cast hmin i (hE hi)) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hm : m ≤ M := (Nat.mul_le_mul_right_iff hu).mp (by rw [eq]; exact_mod_cast hmul)
      have h₁ := variation_multiple (f i) u m
      rw [show (m:ℤ)*u = (Q:ℤ) by exact_mod_cast eq] at h₁
      have h₂ : coeffVariation (coeffDiff u (f i)) ≤ 2 := term_lattice_variation ⟨true,d i⟩
      exact (support_card_le_variation _).trans (h₁.trans (by nlinarith only [Nat.mul_le_mul_left m h₂,hm]))
    have h := card_biUnion_le (s := E) (t := F)
    have H := sum_le_sum lim
    simp only [sum_const,nsmul_eq_mul] at H
    exact (h.trans H).trans (by nlinarith only [Nat.mul_le_mul_right (2*M) (card_le_card hE)])
  · intro x hx i hi
    have hz : x ∉ F i := fun h => hx (mem_biUnion.mpr ⟨i,hi,h⟩)
    have e := Finsupp.notMem_support_iff.mp hz
    change coeffDiff (Q:ℤ) (f i) x = 0 at e
    simpa [f,termCoeffs,Term.value,difference,sub_eq_zero] using e

end Littlewood
