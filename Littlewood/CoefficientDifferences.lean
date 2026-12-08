module

public import Littlewood.ApproximatePeriods

@[expose] public section

/-! Finitely supported integer differences and their squared energy. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

abbrev Coefficients := ℤ →₀ ℤ

def coeffDiff (s : ℤ) (a : Coefficients) : Coefficients :=
  a - a.embDomain (Equiv.addRight s).toEmbedding

@[simp] theorem coeffDiff_apply (s : ℤ) (a : Coefficients) (x : ℤ) :
    coeffDiff s a x = difference s a x := by
  have H := Finsupp.embDomain_apply_self (Equiv.addRight s).toEmbedding a (x-s)
  change a.embDomain _ ((x-s)+s) = _ at H; rw [sub_add_cancel] at H
  simp [coeffDiff,H,difference]

theorem coeffDiff_comm (s t : ℤ) (a : Coefficients) :
    coeffDiff s (coeffDiff t a) = coeffDiff t (coeffDiff s a) := by
  ext x; simp only [coeffDiff_apply,difference]
  rw [show x-s-t = x-t-s by abel]; abel

def coeffEnergy (a : Coefficients) : ℝ := ∑ i ∈ a.support, (a i:ℝ)^2

theorem coeffDiff_energy (s : ℤ) (a : Coefficients) :
    coeffEnergy (coeffDiff s a) = shiftEnergy a a.support s := by
  let X := a.support ∪ a.support.image (·+s)
  have zero (i : ℤ) (hi : i ∉ X) : coeffDiff s a i = 0 := by
    have h₁ : i ∉ a.support := fun h => hi (mem_union_left _ h)
    have h₂ : i-s ∉ a.support := fun h => hi (mem_union_right _ (mem_image.mpr ⟨_,h,by simp⟩))
    simp [difference,Finsupp.notMem_support_iff.mp h₁,Finsupp.notMem_support_iff.mp h₂]
  have he := sum_subset (f := fun j => ((coeffDiff s a j:ℤ):ℝ)^2)
    (show (coeffDiff s a).support ⊆ X from fun i hi => Classical.byContradiction (fun h => Finsupp.mem_support_iff.mp hi (zero i h)))
    (fun i (_ : i ∈ X) (h : i ∉ (coeffDiff s a).support) => by simp [Finsupp.notMem_support_iff.mp h])
  simpa only [coeffEnergy,X,shiftEnergy,coeffDiff_apply] using he

def coeffVector (a : Coefficients) := maskVector a.support (fun j => (a j:ℂ))

@[simp] theorem coeffVector_apply (a : Coefficients) (j : ℤ) : coeffVector a j = (a j:ℂ) := by
  simp only [coeffVector,maskVector_apply]; split
  · rfl
  · next h => simp [Finsupp.notMem_support_iff.mp h]

theorem coeffVector_energy (a : Coefficients) : ‖coeffVector a‖^2 = coeffEnergy a := by
  simpa only [coeffVector,coeffEnergy,norm_int_complex_sq] using maskVector_norm a.support (fun j => (a j:ℂ))

theorem coeffVector_diff (a : Coefficients) (s : ℤ) :
    coeffVector (coeffDiff s a) = coeffVector a-frequencyTranslate s (coeffVector a) := by
  ext j; change coeffVector (coeffDiff s a) j = coeffVector a j - coeffVector a (j-s)
  simp [difference]

theorem signed_shift_energy_bound {a : Coefficients} {S : Set ℤ} {D : ℝ}
    (hD : 0 ≤ D) (hs : ∀ s ∈ S, coeffEnergy (coeffDiff s a) ≤ D) (k : ℕ) :
    ∀ x ∈ k • (S-S), coeffEnergy (coeffDiff x a) ≤ (2*k:ℝ)^2*D := by
  let v := coeffVector a
  let normDiff (z : ℤ) := ‖v-frequencyTranslate z v‖
  have he (z : ℤ) : normDiff z ^ 2 = coeffEnergy (coeffDiff z a) := by rw [← coeffVector_energy, coeffVector_diff]
  have hneg (z : ℤ) : normDiff (-z) = normDiff z := by
    have E : frequencyTranslate z (v-frequencyTranslate (-z) v) = -(v-frequencyTranslate z v) := by
      ext j; change v (j-z)-v (j-z-(-z)) = -(v j-v (j-z)); simp
    have h := norm_frequencyTranslate z (v-frequencyTranslate (-z) v)
    rw [E,norm_neg] at h; exact h.symm
  have hbase (s : ℤ) (hs' : s ∈ S) : normDiff s ≤ Real.sqrt D := Real.le_sqrt_of_sq_le ((he s).le.trans (hs s hs'))
  have hpair (s : ℤ) (hs' : s ∈ S-S) : normDiff s ≤ 2*Real.sqrt D := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Set.mem_sub.mp hs'
    have H : normDiff (u-w) ≤ normDiff u+normDiff (-w) := by simpa only [normDiff,sub_eq_add_neg] using difference_triangle v u (-w)
    rw [hneg] at H; linarith [hbase u hu,hbase w hw]
  have iter (j : ℕ) : ∀ x ∈ j • (S-S), normDiff x ≤ (2*j)*Real.sqrt D := by
    induction j with
    | zero =>
      intro x hx; have : x = 0 := by simpa using hx
      subst x; have ev : frequencyTranslate 0 v = v := by ext i; change v (i-0) = v i; simp
      simp [normDiff,ev]
    | succ j ih =>
      rw [succ_nsmul]; intro x hx; obtain ⟨u,hu,w,hw,rfl⟩ := Set.mem_add.mp hx
      exact (difference_triangle v u w).trans (by push_cast; linarith only [ih u hu,hpair w hw])
  intro x hx; rw [← he,← Real.sq_sqrt hD,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (iter k x hx) 2

end Littlewood
