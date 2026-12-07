import Littlewood.Basic

/-! Two algebraic and compactness steps from the proof of Theorem 4.1. -/
noncomputable section
open Filter
open scoped Topology
namespace Littlewood

/-- A single subsequence decides every integral relation in a countable group.
The eventual relations form a subgroup, saturated when the target is ℤ. -/
theorem stabilize_relations {Γ : Type*} [AddCommGroup Γ] [Countable Γ] (u : ℕ → Γ →+ ℤ) :
    ∃ (φ : ℕ → ℕ) (Λ : AddSubgroup Γ), StrictMono φ ∧
      (∀ c, ∀ᶠ n in atTop, (u (φ n) c = 0 ↔ c ∈ Λ)) ∧
      (∀ (c : Γ) (k : ℤ), k ≠ 0 → k • c ∈ Λ → c ∈ Λ) := by
  classical
  let key (n : ℕ) (c : Γ) : Bool := decide (u n c = 0)
  obtain ⟨b,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq key
  let Λ : AddSubgroup Γ := {
    carrier := {c | ∀ᶠ n in atTop, u (φ n) c = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      filter_upwards [hx,hy] with n hn hm
      simp [hn,hm]
    neg_mem' := by
      intro x hx
      filter_upwards [hx] with n hn
      simp [hn] }
  refine ⟨φ,Λ,hφ,?_,?_⟩
  · intro c
    have hc := (tendsto_pi_nhds.mp hlim) c
    have hev := hc.eventually ((isOpen_discrete ({b c} : Set Bool)).mem_nhds
      (by simp : b c ∈ ({b c} : Set Bool)))
    change ∀ᶠ n in atTop, key (φ n) c = b c at hev
    cases hb : b c with
    | false =>
      have hne : ∀ᶠ n in atTop, u (φ n) c ≠ 0 := by simpa [key,hb] using hev
      have hout : c ∉ Λ := fun h => (hne.and h).exists.elim (fun _ hh => hh.1 hh.2)
      filter_upwards [hne] with n h using iff_of_false h hout
    | true =>
      have hin : c ∈ Λ := by change ∀ᶠ n in atTop, u (φ n) c = 0; simpa [key,hb] using hev
      filter_upwards [show ∀ᶠ n in atTop, u (φ n) c = 0 from hin] with n h using iff_of_true h hin
  · intro c k hk h
    change ∀ᶠ n in atTop, u (φ n) c = 0
    change ∀ᶠ n in atTop, u (φ n) (k • c) = 0 at h
    filter_upwards [h] with n hn
    simpa [map_zsmul, zsmul_eq_mul, hk] using hn

abbrev IntegerLaurent := AddMonoidAlgebra ℤ ℤ

def monomial (a : ℤ) : IntegerLaurent := AddMonoidAlgebra.single a 1

def setPolynomial (A : Finset ℤ) : IntegerLaurent := ∑ a ∈ A, monomial a

theorem setPolynomial_apply (A : Finset ℤ) (a : ℤ) : setPolynomial A a = indicator A a := by
  change (∑ b ∈ A, Finsupp.single b (1:ℤ)) a = _
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', indicator]

private theorem monomial_mul (a b : ℤ) : monomial a * monomial b = monomial (a+b) := by
  unfold monomial
  exact AddMonoidAlgebra.single_mul_single.trans (congrArg (AddMonoidAlgebra.single (a+b)) (one_mul (1:ℤ)))

private theorem monomial_pow (a : ℤ) (n : ℕ) : monomial a ^ n = monomial (n*a) := by
  simp [monomial, AddMonoidAlgebra.single_pow, nsmul_eq_mul]

theorem setPolynomial_AP (p : AP) : setPolynomial p.points =
    monomial p.first * ∑ i ∈ Finset.range p.length, monomial p.step ^ i := by
  change (∑ n ∈ (Finset.range p.length).image _, monomial n) = _
  have hstep : (p.step : ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  rw [Finset.sum_image, Finset.mul_sum]
  · simp only [monomial_pow, monomial_mul]
  · intro i _ j _ hij
    have hh : (i : ℤ)*p.step = (j:ℤ)*p.step := by simpa using hij
    exact_mod_cast (mul_right_cancel₀ hstep hh)

/-- The terminal Laurent polynomial identity in the paper forces the
original finite set to be the progression with the specified endpoints. -/
theorem progression_of_boundary (A : Finset ℤ) (p : AP)
    (h : (1-monomial p.step) * setPolynomial A =
      monomial p.first * (1-monomial ((p.length:ℤ)*p.step))) : A = p.points := by
  have hd : (p.step : ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  have hn : (1 - monomial p.step : IntegerLaurent) ≠ 0 := by
    intro hzero
    have he := congrArg (fun f : IntegerLaurent => f 0) (sub_eq_zero.mp hzero)
    change (Finsupp.single (0:ℤ) (1:ℤ)) 0 = (Finsupp.single (p.step:ℤ) (1:ℤ)) 0 at he
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd] at he
    exact one_ne_zero he
  have hpoly : setPolynomial A = setPolynomial p.points := by
    apply mul_left_cancel₀ hn
    rw [h, setPolynomial_AP, mul_left_comm, mul_neg_geom_sum, monomial_pow]
  ext a
  have hv := congrArg (fun f : IntegerLaurent => f a) hpoly
  change setPolynomial A a = setPolynomial p.points a at hv
  rw [setPolynomial_apply, setPolynomial_apply] at hv
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ p.points <;> simp_all [indicator]

end Littlewood
