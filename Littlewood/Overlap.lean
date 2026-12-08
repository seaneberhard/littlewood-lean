module

public import Littlewood.Basic

@[expose] public section

/-! Modulus selection and progression intersections in Section 2.2. -/
noncomputable section
namespace Littlewood

/-- The modulus selection in Proposition 2.16. The ratio is written as an
inequality without division, valid also at the endpoint λ = 1. -/
theorem select_modulus {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → ℕ)
    (q : ℕ) (Lambda : ℝ) (hL : 1 ≤ Lambda) :
    ∃ E ⊆ I, let Q := q.lcm (E.lcm d)
      (Q : ℝ) ≤ Lambda^I.card * q ∧ ∀ i ∈ I, i ∉ E → Lambda * Q < (Q.lcm (d i) : ℕ) := by
  classical
  let L (E : Finset ι) := q.lcm (E.lcm d)
  let S := I.powerset.filter (fun E => (L E : ℝ) ≤ Lambda^E.card * q)
  have hempty : ∅ ∈ S := by simp [S,L]
  obtain ⟨E,hE,hmax⟩ := S.exists_max_image Finset.card ⟨∅,hempty⟩
  obtain ⟨hsub,hbound⟩ := Finset.mem_filter.mp hE
  have hs := Finset.mem_powerset.mp hsub
  refine ⟨E,hs,hbound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL (Finset.card_le_card hs)) (Nat.cast_nonneg _)),?_⟩
  intro i hi hout
  change Lambda * (L E : ℝ) < ((L E).lcm (d i) : ℕ)
  by_contra! hh
  have heq : L (insert i E) = (L E).lcm (d i) := by
    unfold L
    rw [Finset.lcm_insert]
    change q.lcm ((d i).lcm (E.lcm d)) = (q.lcm (E.lcm d)).lcm (d i)
    rw [Nat.lcm_assoc, Nat.lcm_comm (d i) (E.lcm d)]
  have hins : insert i E ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hs),?_⟩
    rw [heq, Finset.card_insert_of_notMem hout, pow_succ]
    nlinarith only [hh, mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ Lambda)]
  have := hmax _ hins
  simp [hout] at this

private theorem AP.step_dvd_sub (p : AP) {a b : ℤ} (ha : a ∈ p.points) (hb : b ∈ p.points) :
    (p.step : ℤ) ∣ a-b := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨(i:ℤ)-j, by ring⟩

private theorem AP.span (p : AP) {a b : ℤ} (ha : a ∈ p.points) (hb : b ∈ p.points) :
    b-a ≤ ((p.length:ℤ)-1)*p.step := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  have h : (j:ℤ)-i ≤ (p.length:ℤ)-1 := by omega
  linarith only [mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p.step)]

/-- Sharp spacing bound. If k ≥ 1 common points lie in p, their span is at
least (k-1) lcm(p.step,q.step), including when the steps coincide. -/
theorem overlap_spacing (p q : AP) (hne : (p.points ∩ q.points).Nonempty) :
    (((p.points ∩ q.points).card:ℤ)-1)*(p.step.lcm q.step : ℕ)
      ≤ ((p.length:ℤ)-1)*p.step := by
  let S := p.points ∩ q.points
  let l := S.min' hne
  let u := S.max' hne
  let D : ℤ := (p.step.lcm q.step : ℕ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.lcm_pos p.step_pos q.step_pos
  have hl : l ∈ S := S.min'_mem _
  have hu : u ∈ S := S.max'_mem _
  have hdvd (x : ℤ) (hx : x ∈ S) : D ∣ x-l := by
    apply Int.natAbs_dvd_natAbs.mp
    have h₁ := Int.natAbs_dvd_natAbs.mpr (p.step_dvd_sub (Finset.mem_inter.mp hx).1
      (Finset.mem_inter.mp hl).1)
    have h₂ := Int.natAbs_dvd_natAbs.mpr (q.step_dvd_sub (Finset.mem_inter.mp hx).2
      (Finset.mem_inter.mp hl).2)
    exact Nat.lcm_dvd h₁ h₂
  have hcard : S.card ≤ (Finset.Icc (0:ℤ) ((u-l)/D)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x-l)/D)
    · intro x hx
      exact Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (sub_nonneg.mpr (S.min'_le _ hx)) hD.le,
        Int.ediv_le_ediv hD (sub_le_sub_right (S.le_max' _ hx) l)⟩
    · intro x hx y hy he
      have he' := congrArg (fun t : ℤ => t*D) he
      change (x-l)/D*D = (y-l)/D*D at he'
      rw [Int.ediv_mul_cancel (hdvd x hx), Int.ediv_mul_cancel (hdvd y hy)] at he'
      omega
  rw [Int.card_Icc] at hcard
  have hpos : 0 ≤ (u-l)/D := Int.ediv_nonneg (sub_nonneg.mpr (S.le_max' _ hl)) hD.le
  have hbound : (S.card : ℤ)-1 ≤ (u-l)/D := by omega
  exact ((Int.le_ediv_iff_mul_le hD).mp hbound).trans
    (p.span (Finset.mem_inter.mp hl).1 (Finset.mem_inter.mp hu).1)

/-- The counting consequence in Proposition 2.16. -/
theorem sparse_intersection (p q : AP) {Lambda : ℝ} (hL : 0 < Lambda)
    (h : Lambda*p.step < (p.step.lcm q.step : ℕ)) :
    ((p.points ∩ q.points).card : ℝ) ≤ (p.length:ℝ)/Lambda + 1 := by
  by_cases hne : (p.points ∩ q.points).Nonempty
  · have hs : (0 : ℝ) < p.step := by exact_mod_cast p.step_pos
    have hc : (1 : ℝ) ≤ (p.points ∩ q.points).card := by exact_mod_cast Finset.card_pos.mpr hne
    have bound : (((p.points ∩ q.points).card:ℝ)-1)*(p.step.lcm q.step : ℕ)
        ≤ ((p.length:ℝ)-1)*p.step := by exact_mod_cast overlap_spacing p q hne
    have hgap := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hc)
    have hh : (((p.points ∩ q.points).card : ℝ)-1)*Lambda ≤ p.length := by
      apply (le_of_mul_le_mul_right _ hs)
      linarith
    linarith [(le_div_iff₀ hL).mpr hh]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]; positivity

end Littlewood
