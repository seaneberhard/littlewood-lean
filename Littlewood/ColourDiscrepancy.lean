module

public import Littlewood.InverseCorollaries
public import Littlewood.DirichletAsymptotic

@[expose] public section

/-! Transfer of arithmetic progression discrepancy to sets of small
Fourier norm (Proposition 3.23). -/
noncomputable section
open Finset Real
namespace Littlewood

private theorem signed_colour_bound (p : AP) (χ : ℤ → ℤ) (P : ProgressionSum) {M : ℝ}
    (hp : ∀ q : AP,q.points ⊆ p.points → |((∑ x ∈ q.points,χ x :ℤ):ℝ)| ≤ M) :
    |((∑ x ∈ p.points,χ x*value P x :ℤ):ℝ)| ≤ P.length*M := by
  classical
  have row (u : Term) : |((∑ x ∈ p.points,χ x*u.value x :ℤ):ℝ)| ≤ M := by
    obtain ⟨q,_,hq⟩ := p.exists_intersection u.progression
    have hq' : q.points ⊆ p.points := by rw [hq]; exact inter_subset_left
    have eq : (∑ x ∈ p.points,χ x*u.value x)=(if u.positive then (1:ℤ) else -1)*∑ x ∈ q.points,χ x := by
      rw [hq,mul_sum,← filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl; intro x _; by_cases hx : x ∈ u.progression.points <;> simp [Term.value,indicator,hx,mul_comm]
    rw [eq]; split <;> simpa using hp q hq'
  induction P with
  | nil => simp [value]
  | cons u P ih =>
    have h (x : ℤ) : χ x*value (u::P) x=χ x*u.value x+χ x*value P x := mul_add .. 
    simp_rw [h]; rw [sum_add_distrib,Int.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le ..).trans ((add_le_add (row u) ih).trans_eq (add_comm ..))

private theorem colour_error_bound (A : Finset ℤ) (P : ProgressionSum) (p : AP) (χ : ℤ → ℤ)
    (hc : ∀ x ∈ p.points, |χ x| ≤ 1) :
    |∑ x ∈ p.points,χ x*(indicator A x-value P x)| ≤ errorEnergy A P := by
  classical
  apply (abs_sum_le_sum_abs ..).trans
  let S := domain A P
  let e (x : ℤ) := indicator A x-value P x
  have each (x : ℤ) (hx : x ∈ p.points) : |χ x*(indicator A x-value P x)| ≤ e x^2 := by
    rw [abs_mul]; apply (mul_le_mul_of_nonneg_right (hc x hx) (abs_nonneg _)).trans
    rw [one_mul]; change |e x| ≤ e x^2
    have h : |e x|=0 ∨ 1 ≤ |e x| := by have := abs_nonneg (e x); omega
    rcases h with h|h
    · rw [h]; exact sq_nonneg _
    · simpa only [sq_abs,one_mul,← sq] using mul_le_mul_of_nonneg_right h (abs_nonneg (e x))
  apply (sum_le_sum each).trans
  have sub : p.points ∩ S ⊆ S := inter_subset_right
  have eq : (∑ x ∈ p.points ∩ S,e x^2)=∑ x ∈ p.points,e x^2 := by
    apply sum_subset inter_subset_left; intro x hx hn
    have nx : x ∉ S := fun h => hn (mem_inter.mpr ⟨hx,h⟩)
    have na : x ∉ A := fun h => nx (mem_union_left _ h)
    have nu : ∀ u ∈ P,x ∉ u.progression.points := by
      intro u hu hxu; apply nx; exact mem_union_right _ (mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr hu,hxu⟩)
    simp [e,indicator,na,value_eq_zero_outside P x nu]
  rw [← eq]; exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

/-- The discrepancy inequality in Proposition 3.23. The ambient interval
may also be any finite arithmetic progression. -/
theorem inverse_colour_discrepancy (gr : PrimeGreenRuzsa) (K : ℝ) (hK : 0 < K) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (p : AP) (χ : ℤ → ℤ) (C : ℝ), 0 ≤ C →
      (∀ x ∈ p.points, |χ x| ≤ 1) →
      (∀ q : AP,q.points ⊆ p.points → |((∑ x ∈ q.points,χ x:ℤ):ℝ)| ≤ C*(p.length:ℝ)^(1/4:ℝ)) →
      ∀ A ⊆ p.points,A.Nonempty → fourierL1 A ≤ K*log A.card →
        |((∑ x ∈ A,χ x:ℤ):ℝ)| ≤ (C*m+1)*(p.length:ℝ)^(1/4:ℝ) := by
  classical
  obtain ⟨m,hm,h⟩ := inverse_power_bound gr K (1/4) hK (by norm_num) (by norm_num)
  refine ⟨m,hm,?_⟩; intro p χ C hC hc hp A hsub hA hfit
  obtain ⟨P,hP,_,_,he⟩ := h A hA hfit
  have transfer := signed_colour_bound p χ P hp
  have err := colour_error_bound A P p χ hc
  have decomp : (∑ x ∈ A,χ x)=(∑ x ∈ p.points,χ x*value P x)+(∑ x ∈ p.points,χ x*(indicator A x-value P x)) := by
    rw [← sum_add_distrib]
    have eq (x : ℤ) : χ x*value P x+χ x*(indicator A x-value P x)=χ x*indicator A x := by ring
    simp_rw [eq]; rw [← sum_subset hsub (f := fun x => χ x*indicator A x) (fun x _ hx => by simp [indicator,hx])]
    exact sum_congr rfl (fun x hx => by simp [indicator,hx])
  have hlen : (A.card:ℝ) ≤ p.length := by exact_mod_cast (card_le_card hsub).trans_eq p.card_points
  have pc := rpow_le_rpow (Nat.cast_nonneg A.card) hlen (by norm_num : 0 ≤ (1/4:ℝ))
  have er : |((∑ x ∈ p.points,χ x*(indicator A x-value P x):ℤ):ℝ)| ≤ (errorEnergy A P:ℝ) := by exact_mod_cast err
  rw [decomp,Int.cast_add]; apply (abs_add_le ..).trans
  exact (add_le_add (transfer.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP : (P.length:ℝ) ≤ m) (by positivity)))
    (er.trans (he.trans pc))).trans_eq (by ring)

end Littlewood
