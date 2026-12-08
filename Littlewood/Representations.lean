module

public import Littlewood.APGeometry

@[expose] public section

/-! Operations on bounded signed progression representations. -/
noncomputable section
namespace Littlewood

def Realized (N K : ℕ) (f : ℤ → ℤ) : Prop :=
  ∃ P : ProgressionSum, admissible N K P ∧ ∀ x, value P x = f x

namespace Realized

theorem mono {N K N' K' : ℕ} {f : ℤ → ℤ} (h : Realized N K f)
    (hn : N ≤ N') (hk : K ≤ K') : Realized N' K' f := by
  obtain ⟨P,⟨hl,hm⟩,hP⟩ := h
  exact ⟨P,⟨hl.trans hk,fun p hp => (hm p hp).trans hn⟩,hP⟩

theorem zero (N K : ℕ) : Realized N K (fun _ => 0) := by
  exact ⟨[],⟨Nat.zero_le _,by simp⟩,fun _ => rfl⟩

theorem single (p : AP) : Realized p.length 1 (indicator p.points) := by
  refine ⟨[⟨true,p⟩],⟨by simp,?_⟩,fun x => by simp [value,Term.value]⟩
  simp

theorem add {N K L : ℕ} {f g : ℤ → ℤ} (hf : Realized N K f) (hg : Realized N L g) :
    Realized N (K+L) (fun x => f x+g x) := by
  obtain ⟨P,⟨hp,hP⟩,ep⟩ := hf
  obtain ⟨Q,⟨hq,hQ⟩,eq⟩ := hg
  refine ⟨P++Q,⟨by simpa using Nat.add_le_add hp hq,?_⟩,?_⟩
  · intro a ha; rcases List.mem_append.mp ha with ha | ha
    · exact hP _ ha
    · exact hQ _ ha
  · intro x; simp [value,← ep,← eq]

private def flipTerm (t : Term) : Term := ⟨!t.positive,t.progression⟩

private theorem flipTerm_value (t : Term) (x : ℤ) : (flipTerm t).value x = -t.value x := by
  rcases t with ⟨b,p⟩; cases b <;> simp [flipTerm,Term.value]

theorem neg {N K : ℕ} {f : ℤ → ℤ} (hf : Realized N K f) :
    Realized N K (fun x => -f x) := by
  obtain ⟨P,⟨hl,hm⟩,he⟩ := hf
  refine ⟨P.map flipTerm,⟨by simpa using hl,?_⟩,?_⟩
  · intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact hm q hq
  · intro x; change _ = -f x; rw [← he x]
    clear he hl hm
    induction P with
    | nil => simp [value]
    | cons p P ih =>
      change (flipTerm p).value x + value (P.map flipTerm) x = -(p.value x + value P x)
      rw [flipTerm_value,ih]; ring

theorem sum {ι : Type*} (I : Finset ι) {N K : ℕ} (f : ι → ℤ → ℤ)
    (h : ∀ i ∈ I, Realized N K (f i)) :
    Realized N (I.card*K) (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero N 0
  | @insert i I hi ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simpa [hi,add_mul,add_comm] using h₁.add h₂

theorem int_mul {N K : ℕ} {f : ℤ → ℤ} (h : Realized N K f) (c : ℤ) :
    Realized N (c.natAbs*K) (fun x => c*f x) := by
  have natCase (m : ℕ) : Realized N (m*K) (fun x => (m:ℤ)*f x) := by
    induction m with
    | zero => simpa using zero N 0
    | succ m ih => simpa [Nat.succ_eq_add_one,add_mul] using ih.add h
  cases c with
  | ofNat m => exact natCase m
  | negSucc m =>
    change Realized N ((m+1)*K) (fun x => Int.negSucc m * f x)
    have hz : Int.negSucc m = -((m+1 : ℕ) : ℤ) := rfl
    rw [hz]
    simpa only [neg_mul] using (natCase (m+1)).neg

end Realized
end Littlewood
