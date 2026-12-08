module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Bound

@[expose] public section

/-! Dyadic termination in the proof of Proposition 4.9. A diagram records
its two Boolean rays and the finite set of monomials in the other rows. -/
namespace Littlewood
namespace Diagrams

structure Ray where
  coeff : ℤ → Bool
  left : ℤ
  right : ℤ
  below : ∀ k < left, coeff k = false
  above : ∀ k, right ≤ k → coeff k = true

def Ray.Simple (r : Ray) : Prop := ∃ b : ℤ, ∀ k, r.coeff k = true ↔ b ≤ k

def Ray.Window (r : Ray) (a b : ℤ) : Prop :=
  (∀ k < a, r.coeff k = false) ∧ (∀ k, b ≤ k → r.coeff k = true)

def Ray.part (r : Ray) (i : ℤ) : Ray where
  coeff k := r.coeff (2*k+i)
  left := (r.left-i+1)/2
  right := (r.right-i+1)/2
  below := fun k hk => r.below _ (by omega)
  above := fun k hk => r.above _ (by omega)

theorem Ray.simple_of_unit_window (r : Ray) {a : ℤ} (h : r.Window a (a+1)) : r.Simple := by
  refine ⟨if r.coeff a then a else a+1, ?_⟩
  intro k
  rcases lt_trichotomy k a with hk | rfl | hk
  · rw [h.1 k hk]
    split <;> simp_all
    all_goals omega
  · cases hval : r.coeff k <;> simp
  · rw [h.2 k (by omega)]
    split <;> simp_all
    all_goals omega

structure Diagram where
  α : Ray
  β : Ray
  extra : Finset (ℤ × ℤ)
  off_rays : ∀ p ∈ extra, p.2 ≠ 0 ∧ p.2 ≠ 1

def Diagram.SimpleRays (D : Diagram) : Prop := D.α.Simple ∧ D.β.Simple

/-- Coefficient extraction at indices 2k+i, including the finite rows. -/
def Diagram.part (D : Diagram) (i : ℤ) : Diagram where
  α := D.α.part i
  β := D.β.part i
  extra := (D.extra.filter (fun p => p.1 % 2 = i % 2)).image (fun p => ((p.1-i)/2,p.2))
  off_rays := by
    rintro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact D.off_rays q (Finset.mem_filter.mp hq).1

theorem mem_extra_part_iff (D : Diagram) (i k m : ℤ) :
    (k,m) ∈ (D.part i).extra ↔ (2*k+i,m) ∈ D.extra := by
  simp only [Diagram.part, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k',m'⟩,⟨hq,hmod⟩,hdiv,hm⟩
    change k' % 2 = i % 2 at hmod
    change (k'-i)/2 = k at hdiv
    change m' = m at hm
    have he : k' = 2*k+i := by omega
    simpa [he,hm] using hq
  · intro h
    exact ⟨(2*k+i,m), ⟨h,by dsimp; omega⟩, by dsimp; omega,rfl⟩

private theorem window_part (r : Ray) {a L : ℤ} (h : r.Window a (a+2*L)) (i : ℤ) :
    (r.part i).Window ((a-i+1)/2) ((a-i+1)/2+L) := by
  constructor
  · intro k hk; exact h.1 _ (by omega)
  · intro k hk; exact h.2 _ (by omega)

/-- An induction principle on all diagrams. The extra rows may be arbitrarily
far from the origin and do not enter the termination measure. -/
theorem dyadic_induction (P : Diagram → Prop)
    (base : ∀ D, D.SimpleRays → P D)
    (step : ∀ D, ¬ D.SimpleRays → P (D.part 0) → P (D.part 1) → P D) :
    ∀ D, P D := by
  have run (n : ℕ) : ∀ (D : Diagram) (a : ℤ),
      D.α.Window a (a+2^n) → D.β.Window a (a+2^n) → P D := by
    induction n with
    | zero =>
      intro D a hα hβ
      exact base _ ⟨D.α.simple_of_unit_window (by simpa using hα),
        D.β.simple_of_unit_window (by simpa using hβ)⟩
    | succ n ih =>
      intro D a hα hβ
      by_cases hs : D.SimpleRays
      · exact base _ hs
      · have pass (i : ℤ) : P (D.part i) := by
          apply ih _ ((a-i+1)/2)
          · exact window_part _ (by simpa [pow_succ, mul_comm] using hα) _
          · exact window_part _ (by simpa [pow_succ, mul_comm] using hβ) _
        exact step D hs (pass 0) (pass 1)
  intro D
  let a := min D.α.left D.β.left
  let b := max D.α.right D.β.right
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b-a) (by decide : (1:ℤ) < 2)
  apply run n D a
  · exact ⟨fun k hk => D.α.below _ (hk.trans_le (min_le_left _ _)),
      fun k hk => D.α.above _ (by have := le_max_left D.α.right D.β.right; dsimp [b] at hn; omega)⟩
  · exact ⟨fun k hk => D.β.below _ (hk.trans_le (min_le_right _ _)),
      fun k hk => D.β.above _ (by have := le_max_right D.α.right D.β.right; dsimp [b] at hn; omega)⟩

/-- Application to the tail functional of Section 4.3. An arbitrary lower
bound on simple rays survives every depth of bisection. -/
theorem tail_lower_of_bisection (T : Diagram → ℝ) (c : ℝ)
    (base : ∀ D, D.SimpleRays → c ≤ T D)
    (bisect : ∀ D, ¬ D.SimpleRays → (T (D.part 0) + T (D.part 1))/2 ≤ T D) :
    ∀ D, c ≤ T D :=
  dyadic_induction _ base (fun D hs h₀ h₁ => by linarith [bisect D hs])

end Diagrams
end Littlewood
