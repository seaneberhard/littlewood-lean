module

public import Littlewood.IntervalEnergy

@[expose] public section

/-! The two extreme coefficients obtained by taking a first difference
along the step character. In an off-lattice string both belong to the
same coset modulo that character. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Littlewood

theorem string_ends {ι E : Type*} [Fintype ι] [AddCommGroup E] (w : ι → E)
    (z : E) (free : Function.Injective (fun k : ℤ => k • z)) (s : ι) :
    ∃ i j : ι, ∃ n : ℤ,0<n ∧ w j+z=w i+n • z ∧
      (∃ k : ℤ,w i=w s+k • z) ∧ (∀ l,w l+z ≠ w i) ∧ (∀ l,w l ≠ w j+z) := by
  let I : Finset ι := univ.filter fun t => ∃ k : ℤ,w t=w s+k • z
  have sI : s ∈ I := mem_filter.mpr ⟨mem_univ _,0,by simp⟩
  let pos (t : ι) : ℤ := if h : ∃ k : ℤ,w t=w s+k • z then h.choose else 0
  have spec (t : ι) (ht : t ∈ I) : w t=w s+pos t • z := by
    have h := (mem_filter.mp ht).2; dsimp only [pos]; rw [dif_pos h]; exact h.choose_spec
  obtain ⟨i,hi,low⟩ := exists_min_image I pos ⟨s,sI⟩
  obtain ⟨j,hj,high⟩ := exists_max_image I pos ⟨s,sI⟩
  let n := pos j+1-pos i
  have npos : 0<n := by dsimp [n]; have := low j hj; omega
  refine ⟨i,j,n,npos,?_,⟨pos i,spec i hi⟩,?_,?_⟩
  · rw [spec i hi,spec j hj]; dsimp only [n]; simp only [sub_zsmul,add_zsmul,one_zsmul]; abel
  · intro l eq
    have raw : w l=w s+(pos i-1) • z := by rw [sub_zsmul,one_zsmul,← add_assoc,← spec i hi,← eq]; abel
    have hl : l ∈ I := mem_filter.mpr ⟨mem_univ _,_,raw⟩
    have k := free (add_left_cancel ((spec l hl).symm.trans raw))
    have := low l hl; omega
  · intro l eq
    have raw : w l=w s+(pos j+1) • z := by rw [add_zsmul,one_zsmul,← add_assoc,← spec j hj,eq]
    have hl : l ∈ I := mem_filter.mpr ⟨mem_univ _,_,raw⟩
    have k := free (add_left_cancel ((spec l hl).symm.trans raw))
    have := high l hl; omega

theorem DefectSequence.limiting_sites_injective {u v r : ℕ} (D : DefectSequence u v) (φ : ℕ → ℕ)
    (M : DefectIndex u v → Fin r → ℤ)
    (stable : ∀ c : DefectIndex u v → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) :
    Function.Injective (fun s : DefectSite u v => M (.inr s)) := by
  intro s t eq
  let c : DefectIndex u v → ℤ := Pi.single (.inr s) 1-Pi.single (.inr t) 1
  have eval (v : DefectIndex u v → ℤ) : (∑ i,c i*v i)=v (.inr s)-v (.inr t) := by
    simp only [c,Pi.sub_apply,sub_mul,sum_sub_distrib,Pi.single_apply,ite_mul,zero_mul,one_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  obtain ⟨n,hn⟩ := (stable c).exists
  have h := hn.mpr (fun j => by simpa only [eval,sub_eq_zero] using congrFun eq j)
  have site (m : DefectSite u v) : D.frequencies (φ n) (.inr m)=D.sitePoint (φ n) m-(D.cores (φ n)).first := by cases m <;> rfl
  apply D.sitePoint_injective (φ n)
  rw [eval,sub_eq_zero,site,site,sub_left_inj] at h
  exact h

theorem DefectSequence.free_step {u v r : ℕ} (D : DefectSequence u v) (φ : ℕ → ℕ)
    (M : DefectIndex u v → Fin r → ℤ)
    (stable : ∀ c : DefectIndex u v → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) :
    Function.Injective (fun k : ℤ => k • M (.inl false)) := by
  intro a b eq
  let c : DefectIndex u v → ℤ := Pi.single (.inl false) (a-b)
  have eval (v : DefectIndex u v → ℤ) : (∑ i,c i*v i)=(a-b)*v (.inl false) := by
    simp only [c,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  obtain ⟨n,h⟩ := (stable c).exists
  have e := h.mpr (fun j => by rw [eval,sub_mul,sub_eq_zero]; exact congrFun eq j)
  rw [eval] at e
  have nz : D.frequencies (φ n) (.inl false) ≠ 0  := by
    change ((D.cores (φ n)).step:ℤ) ≠ 0
    exact_mod_cast (D.cores (φ n)).step_pos.ne' 
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nz)

end Littlewood
