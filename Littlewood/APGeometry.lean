module

public import Littlewood.Overlap

@[expose] public section

/-! Integer progressions as intersections of intervals and congruence classes. -/
noncomputable section
namespace Littlewood
namespace AP

def stop (p : AP) : ℤ := p.first + (p.length:ℤ)*p.step

theorem mem_points (p : AP) (x : ℤ) :
    x ∈ p.points ↔ p.first ≤ x ∧ x < p.stop ∧ (p.step:ℤ) ∣ x-p.first := by
  have hs : (0:ℤ) < p.step := by exact_mod_cast p.step_pos
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi' : (i:ℤ) < p.length := by exact_mod_cast Finset.mem_range.mp hi
    refine ⟨by simpa only [le_add_iff_nonneg_right] using mul_nonneg (Int.natCast_nonneg i) hs.le, ?_, ⟨i,by ring⟩⟩
    exact add_lt_add_right (mul_lt_mul_of_pos_right hi' hs) _
  · rintro ⟨hlo,hhi,j,hj⟩
    have hcast : 0 ≤ j := by
      apply nonneg_of_mul_nonneg_right _ hs
      omega
    have hj' : j < p.length := by
      apply (mul_lt_mul_iff_left₀ hs).mp
      dsimp [stop] at hhi
      rw [mul_comm] at hj
      omega
    exact Finset.mem_image.mpr ⟨j.toNat,Finset.mem_range.mpr (by omega),by
      rw [Int.toNat_of_nonneg hcast, mul_comm]; omega⟩

theorem lattice_segment (d : ℕ) (hd : 0 < d) (a lo hi : ℤ) :
    ∃ p : AP, p.step = d ∧ ∀ x, x ∈ p.points ↔ lo ≤ x ∧ x < hi ∧ (d:ℤ) ∣ x-a := by
  let S := (Finset.Ico lo hi).filter (fun x => (d:ℤ) ∣ x-a)
  have hs (x) : x ∈ S ↔ lo ≤ x ∧ x < hi ∧ (d:ℤ) ∣ x-a := by simp [S,and_assoc]
  by_cases h : S.Nonempty
  · let l := S.min' h
    let u := S.max' h
    have hl := (hs l).mp (S.min'_mem h)
    have hu := (hs u).mp (S.max'_mem h)
    have hlu : l ≤ u := S.min'_le _ (S.max'_mem h)
    have hdiv : (d:ℤ) ∣ u-l := by simpa using dvd_sub hu.2.2 hl.2.2
    have hd' : (0:ℤ) < d := by exact_mod_cast hd
    let k := (u-l)/(d:ℤ)
    have hk : 0 ≤ k := Int.ediv_nonneg (sub_nonneg.mpr hlu) hd'.le
    have he : k*(d:ℤ) = u-l := Int.ediv_mul_cancel hdiv
    let p : AP := ⟨l,d,hd,k.toNat+1⟩
    have hstop : p.stop = u+d := by
      dsimp [p,stop]; push_cast; rw [Int.toNat_of_nonneg hk,add_mul,he]; ring
    refine ⟨p,rfl,fun x => ?_⟩
    rw [mem_points,hstop]
    change (l ≤ x ∧ x < u+d ∧ (d:ℤ) ∣ x-l) ↔ _
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      have hdif : (d:ℤ) ∣ x-u := by simpa using dvd_sub h₃ hdiv
      have hxu : x ≤ u := by
        by_contra! hh
        have hh' := Int.le_of_dvd (show 0 < x-u by omega) hdif
        omega
      exact ⟨hl.1.trans h₁,hxu.trans_lt hu.2.1,by simpa using dvd_add h₃ hl.2.2⟩
    · intro hx
      have hxS := (hs x).mpr hx
      exact ⟨S.min'_le _ hxS,by have := S.le_max' _ hxS; omega,by
        simpa using dvd_sub hx.2.2 hl.2.2⟩
  · refine ⟨⟨a,d,hd,0⟩,rfl,fun x => ?_⟩
    simp only [points,Finset.range_zero,Finset.image_empty,Finset.notMem_empty,false_iff]
    exact fun hx => h ⟨x,(hs x).mpr hx⟩

/-- Intersect an arbitrary bounded interval with a given congruence class. -/
def segment (d : ℕ) (hd : 0 < d) (a lo hi : ℤ) : AP :=
  (lattice_segment d hd a lo hi).choose

theorem segment_step (d : ℕ) (hd : 0 < d) (a lo hi : ℤ) :
    (segment d hd a lo hi).step = d := (lattice_segment d hd a lo hi).choose_spec.1

theorem mem_segment (d : ℕ) (hd : 0 < d) (a lo hi x : ℤ) :
    x ∈ (segment d hd a lo hi).points ↔ lo ≤ x ∧ x < hi ∧ (d:ℤ) ∣ x-a :=
  (lattice_segment d hd a lo hi).choose_spec.2 x

private theorem dvd_lcm_cast {d e : ℕ} {x : ℤ} :
    (↑(d.lcm e):ℤ) ∣ x ↔ (d:ℤ) ∣ x ∧ (e:ℤ) ∣ x := by
  constructor
  · intro h
    have hd : (d:ℤ) ∣ (d.lcm e:ℕ) := by exact_mod_cast Nat.dvd_lcm_left d e
    have he : (e:ℤ) ∣ (d.lcm e:ℕ) := by exact_mod_cast Nat.dvd_lcm_right d e
    exact ⟨hd.trans h,he.trans h⟩
  · rintro ⟨h₁,h₂⟩
    exact Int.natAbs_dvd_natAbs.mp (Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr h₁)
      (Int.natAbs_dvd_natAbs.mpr h₂))

theorem exists_intersection (p q : AP) :
    ∃ r : AP, r.step = p.step.lcm q.step ∧ r.points = p.points ∩ q.points := by
  let d := p.step.lcm q.step
  have hd := Nat.lcm_pos p.step_pos q.step_pos
  by_cases h : (p.points ∩ q.points).Nonempty
  · obtain ⟨a,ha⟩ := h
    have hp := ((p.mem_points a).mp (Finset.mem_inter.mp ha).1).2.2
    have hq := ((q.mem_points a).mp (Finset.mem_inter.mp ha).2).2.2
    let lo := max p.first q.first
    let hi := min p.stop q.stop
    refine ⟨segment d hd a lo hi,segment_step ..,?_⟩
    ext x
    rw [mem_segment, Finset.mem_inter,mem_points,mem_points,max_le_iff,lt_min_iff]
    dsimp [d] at *
    rw [dvd_lcm_cast]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
      exact ⟨⟨h₁,h₃,by simpa using dvd_add h₅ hp⟩,⟨h₂,h₄,by simpa using dvd_add h₆ hq⟩⟩
    · rintro ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩⟩
      exact ⟨⟨h₁,h₄⟩,⟨h₂,h₅⟩,by simpa using dvd_sub h₃ hp,by simpa using dvd_sub h₆ hq⟩
  · exact ⟨⟨0,d,hd,0⟩,rfl,by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp [points]⟩

end AP
end Littlewood
