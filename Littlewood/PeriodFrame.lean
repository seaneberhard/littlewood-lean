module

public import Littlewood.OneShiftInverse
public import Littlewood.Overlap

@[expose] public section

/-! Uniform choice of a period in the induction in Lemma 2.21.
A finite family of reference progressions suffices for every progression
of large mass for the same law. -/
noncomputable section
open MeasureTheory Finset
namespace Littlewood

private def frameUnion (F : Finset AP) : Set ℤ := ⋃ p ∈ F, (p.points : Set ℤ)

theorem progression_overlap_frame (μ : Measure ℤ) [IsProbabilityMeasure μ] (E : Set AP)
    {r : ℝ} (hr : 0 < r) (hm : ∀ p ∈ E, r ≤ μ.real (p.points : Set ℤ))
    (N : ℕ) (hN : 2 < N*r) :
    ∃ F : Finset AP, (F : Set AP) ⊆ E ∧ F.card ≤ N ∧
      ∀ q ∈ E, ∃ p ∈ F, r/(2*N) ≤ μ.real ((q.points : Set ℤ) ∩ p.points) := by
  classical
  have hn : 0 < (N:ℝ) := by by_contra! h; nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hr.le,hN]
  let δ := r/(2*N)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hd : (N:ℝ)*δ = r/2 := by dsimp [δ]; field_simp; ring
  by_contra hno
  push_neg at hno
  have gen (n : ℕ) (h : n ≤ N) : ∃ F : Finset AP, (F : Set AP) ⊆ E ∧ F.card = n ∧ n*(r/2) ≤ μ.real (frameUnion F) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp,by simp [frameUnion]⟩
    | succ n ih =>
      obtain ⟨F,hF,hcard,hU⟩ := ih (by omega)
      obtain ⟨q,hq,hs⟩ := hno F hF (by omega)
      have hnew : q ∉ F := by
        intro h'; have ha := hs q h'
        rw [Set.inter_self] at ha
        have hdn : δ ≤ r := by
          have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
          have hb := mul_le_mul_of_nonneg_right h1 hδ.le; linarith [hd]
        exact (not_lt_of_ge (hdn.trans (hm q hq))) ha
      have he : (q.points : Set ℤ) ∩ frameUnion F = ⋃ p ∈ F, ((q.points : Set ℤ) ∩ p.points) := by ext x; simp [frameUnion]
      have hu := measureReal_biUnion_finset_le (μ := μ) F (fun p => (q.points : Set ℤ) ∩ p.points)
      rw [← he] at hu
      have hh := sum_le_sum (fun p (hp : p ∈ F) => (hs p hp).le)
      change (∑ p ∈ F, μ.real ((q.points : Set ℤ) ∩ p.points)) ≤ ∑ _p ∈ F, δ at hh
      simp only [sum_const,nsmul_eq_mul,hcard] at hh
      have hb := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N by exact_mod_cast (show n ≤ N by omega)) hδ.le
      have hj := measureReal_union_add_inter (μ := μ) (s := (q.points : Set ℤ)) (t := frameUnion F) (Set.to_countable _).measurableSet
      have he' : frameUnion (insert q F) = (q.points : Set ℤ) ∪ frameUnion F := by ext x; simp [frameUnion]
      refine ⟨insert q F,by simpa using Set.insert_subset hq hF,by simp [hnew,hcard],?_⟩
      rw [he']; push_cast; linarith only [hU,hm q hq,hu,hh,hb,hd,hj]
  obtain ⟨F,_,_,hmass⟩ := gen N le_rfl
  have hh := measureReal_mono (μ := μ) (Set.subset_univ (frameUnion F))
  rw [probReal_univ] at hh; linarith only [hN,hmass,hh]

theorem atom_bound_finset (μ : Measure ℤ) [IsProbabilityMeasure μ] {L t : ℝ}
    (ha : ∀ x, μ.real {x} ≤ L/t) (F : Finset ℤ) :
    μ.real (F : Set ℤ) ≤ F.card*(L/t) := by
  have H := measureReal_biUnion_finset_le (μ := μ) F (fun x => ({x} : Set ℤ))
  have h : (⋃ x ∈ F, ({x}:Set ℤ)) = (F:Set ℤ) := by ext; simp
  rw [h] at H
  exact H.trans (by simpa using sum_le_sum (s := F) (fun x _ => ha x))

private theorem overlap_lcm_ratio (p q : AP) {a K t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hscale : 2 ≤ a*t) (hlen : (p.length:ℝ) ≤ K*t) (hm : a*t ≤ (p.points ∩ q.points).card) :
    p.step.lcm q.step / p.step ≤ ⌈2*K/a⌉₊ := by
  have nonempty := card_pos.mp (show 0 < (p.points ∩ q.points).card by exact_mod_cast (show 0 < ((p.points ∩ q.points).card:ℝ) by linarith))
  let d := p.step.lcm q.step / p.step
  have hex : d*p.step = p.step.lcm q.step := Nat.div_mul_cancel (Nat.dvd_lcm_left ..)
  have hsp : (((p.points ∩ q.points).card:ℝ)-1)*(p.step.lcm q.step:ℕ) ≤ ((p.length:ℝ)-1)*p.step := by exact_mod_cast overlap_spacing p q nonempty
  rw [← hex, Nat.cast_mul] at hsp
  have hp : 0 < (p.step:ℝ) := by exact_mod_cast p.step_pos
  have hs : (((p.points ∩ q.points).card:ℝ)-1)*d ≤ (p.length:ℝ)-1 := by
    apply le_of_mul_le_mul_right _ hp; linarith only [hsp]
  have hhalf : a*t/2 ≤ ((p.points ∩ q.points).card:ℝ)-1 := by linarith
  have hd : (d:ℝ)*a ≤ 2*K := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg d),hs,hlen]
  exact_mod_cast ((le_div_iff₀ ha).mpr hd).trans (Nat.le_ceil _)

private def candidateSteps (s B : ℕ) : Finset ℕ :=
  ((range (B+1)) ×ˢ (range (B+1))).image (fun p => p.1*s/p.2)

private theorem candidateSteps_size (s B : ℕ) : (candidateSteps s B).card ≤ (B+1)^2 := by
  exact card_image_le.trans (by simp [sq])

/-- All possible steps of short progressions carrying mass r lie in
one uniformly bounded finite set. The set may depend on the law and t. -/
theorem finite_popular_steps {r K L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (μ : Measure ℤ) [IsProbabilityMeasure μ],
    (∀ x, μ.real {x} ≤ L/t) → ∃ D : Finset ℕ, D.card ≤ C ∧
    ∀ p : AP, (p.length:ℝ) ≤ K*t → r ≤ μ.real (p.points : Set ℤ) → p.step ∈ D := by
  classical
  let N := ⌈3/r⌉₊
  have hN : 2 < (N:ℝ)*r := by
    have h := (div_le_iff₀ hr).mp (Nat.le_ceil (3/r)); dsimp [N]; linarith
  have hn : 0 < (N:ℝ) := by by_contra! h; nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hr.le,hN]
  let δ := r/(2*N)
  let a := δ/L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 0 < a := div_pos hδ hL
  let B := ⌈2*K/a⌉₊
  refine ⟨N*(B+1)^2,2/a,?_⟩
  intro t ht₀ ht μ _ hatom
  have hscale := (div_le_iff₀ ha).mp ht₀
  let E := {p : AP | (p.length:ℝ) ≤ K*t ∧ r ≤ μ.real (p.points : Set ℤ)}
  obtain ⟨F,hF,hFN,hcov⟩ := progression_overlap_frame μ E hr (fun p hp => hp.2) N hN
  refine ⟨F.biUnion (fun p => candidateSteps p.step B),?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum (fun p (_ : p ∈ F) => candidateSteps_size p.step B)).trans (by simp; gcongr))
  intro q hlen hmass
  obtain ⟨p,hp,hover⟩ := hcov q ⟨hlen,hmass⟩
  have hm : a*t ≤ (p.points ∩ q.points).card := by
    have h := atom_bound_finset μ hatom (p.points ∩ q.points)
    rw [coe_inter,Set.inter_comm] at h
    have h' : δ*t ≤ (p.points ∩ q.points).card*L := (le_div_iff₀ ht).mp (by rw [mul_div_assoc]; exact hover.trans h)
    dsimp only [a]; rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hL).mpr h'
  have ha' : 2 ≤ a*t := by linarith
  have h₁ := overlap_lcm_ratio p q ha ht ha' (hF hp).1 hm
  have h₂ := overlap_lcm_ratio q p ha ht ha' hlen (by simpa [inter_comm] using hm)
  rw [Nat.lcm_comm q.step p.step] at h₂
  let v := p.step.lcm q.step
  have hpos : 0 < v/q.step := Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos p.step_pos q.step_pos) (Nat.dvd_lcm_right ..)) q.step_pos
  apply mem_biUnion.mpr; refine ⟨p,hp,mem_image.mpr ⟨(v/p.step,v/q.step),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁),mem_range.mpr (Nat.lt_succ_of_le h₂)⟩,?_⟩⟩
  change v/p.step*p.step/(v/q.step) = q.step
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_left ..)]
  apply Nat.div_eq_of_eq_mul_left hpos; rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_lcm_right ..)]

end Littlewood
