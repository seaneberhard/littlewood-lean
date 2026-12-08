module

public import Littlewood.APGeometry

@[expose] public section

/-! Splitting one progression around a second with a commensurate step. -/
noncomputable section
namespace Littlewood
namespace AP

/-- Refine a progression into its residue classes after multiplying its step by m. -/
theorem split_classes (p : AP) (m : ℕ) (hm : 0 < m) :
    ∃ U : Fin m → AP, (∀ j, (U j).step = m*p.step) ∧
      (∀ j, (U j).points ⊆ p.points) ∧
      ∀ x, ∑ j, indicator (U j).points x = indicator p.points x := by
  let d := m*p.step
  have hd : 0 < d := Nat.mul_pos hm p.step_pos
  let a (j : Fin m) : ℤ := p.first+(j.val:ℤ)*p.step
  let U (j : Fin m) := segment d hd (a j) p.first p.stop
  have hs : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  have hsub (j : Fin m) : (U j).points ⊆ p.points := by
    intro x hx
    obtain ⟨hl,hr,t,ht⟩ := (mem_segment ..).mp hx
    apply (mem_points ..).mpr
    refine ⟨hl,hr,⟨(j.val:ℤ)+m*t,?_⟩⟩
    dsimp [a,d] at ht
    push_cast at ht
    linarith
  refine ⟨U,fun j => segment_step ..,hsub,fun x => ?_⟩
  by_cases hx : x ∈ p.points
  · obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    let j : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩
    have he (i : Fin m) : p.first + (n:ℤ)*p.step ∈ (U i).points ↔ i = j := by
      rw [mem_segment]
      have hp := (p.mem_points _).mp hx
      rw [and_iff_right hp.1,and_iff_right hp.2.1]
      dsimp [a,d]
      push_cast
      rw [show p.first+(n:ℤ)*p.step-(p.first+(i.val:ℤ)*p.step) =
        ((n:ℤ)-i.val)*p.step by ring,Int.mul_dvd_mul_iff_right hs,← Int.modEq_iff_dvd]
      change (i.val:ℤ) ≡ (n:ℤ) [ZMOD (m:ℤ)] ↔ i = j
      rw [Int.natCast_modEq_iff]
      change i.val % m = n % m ↔ i = j
      rw [Nat.mod_eq_of_lt i.isLt]
      exact @Fin.ext_iff m i j |>.symm
    simp only [indicator,he,if_pos hx,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · simp only [indicator,if_neg hx,if_neg (fun h => hx (hsub _ h)),Finset.sum_const_zero]

/-- Removing a progression whose step divides the ambient step leaves at most
two intervals on the ambient lattice. Empty pieces are allowed. -/
theorem remove_dividing (p q : AP) (hd : q.step ∣ p.step) :
    ∃ u v : AP, (u.points ⊆ p.points \ q.points) ∧ (v.points ⊆ p.points \ q.points) ∧
      ∀ x, indicator u.points x + indicator v.points x = indicator (p.points \ q.points) x := by
  have hd' : (q.step:ℤ) ∣ (p.step:ℤ) := by exact_mod_cast hd
  by_cases hab : (q.step:ℤ) ∣ p.first-q.first
  · let u := segment p.step p.step_pos p.first p.first (min p.stop q.first)
    let v := segment p.step p.step_pos p.first (max p.first q.stop) p.stop
    have hq (x : ℤ) (hx : x ∈ p.points) : x ∈ q.points ↔ q.first ≤ x ∧ x < q.stop := by
      rw [mem_points, ← and_assoc,and_iff_left]
      simpa using dvd_add (hd'.trans ((mem_points ..).mp hx).2.2) hab
    have hu (x : ℤ) : x ∈ u.points ↔ x ∈ p.points ∧ x < q.first := by
      rw [show u = _ from rfl,mem_segment,p.mem_points,lt_min_iff]; tauto
    have hv (x : ℤ) : x ∈ v.points ↔ x ∈ p.points ∧ q.stop ≤ x := by
      rw [show v = _ from rfl,mem_segment,p.mem_points,max_le_iff]; tauto
    have ord : q.first ≤ q.stop := by
      unfold stop; exact le_add_of_nonneg_right (by positivity)
    refine ⟨u,v,?_,?_,fun x => ?_⟩
    · intro x hx; obtain ⟨hx,hlo⟩ := (hu x).mp hx
      exact Finset.mem_sdiff.mpr ⟨hx,fun h => (not_le.mpr hlo) ((hq _ hx).mp h).1⟩
    · intro x hx; obtain ⟨hx,hhi⟩ := (hv x).mp hx
      exact Finset.mem_sdiff.mpr ⟨hx,fun h => (not_lt.mpr hhi) ((hq _ hx).mp h).2⟩
    · by_cases hx : x ∈ p.points
      · simp only [indicator,hu,hv,Finset.mem_sdiff,hx,hq _ hx,true_and]
        split_ifs <;> omega
      · simp [indicator,hu,hv,hx]
  · have hdis : p.points \ q.points = p.points := by
      ext x; rw [Finset.mem_sdiff]; constructor
      · exact And.left
      intro hx; refine ⟨hx,fun hq => hab ?_⟩
      simpa using dvd_sub ((mem_points ..).mp hq).2.2 (hd'.trans ((mem_points ..).mp hx).2.2)
    let v : AP := ⟨0,1,by decide,0⟩
    have hv : v.points = ∅ := by simp [v,points]
    exact ⟨p,v,by rw [hdis],by simp [hv],fun x => by simp [hdis,hv,indicator]⟩

end AP
end Littlewood
