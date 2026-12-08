module

public import Littlewood.SingleLinkedWindow

@[expose] public section

/-! Reduce the one-class bound to progressions of exactly the same
step. The support is taken after all signed cancellations. -/
noncomputable section
open Finset Real MeasureTheory
namespace Littlewood

private theorem split_term (u : Term) (q : ℕ) (hq : 0 < q) (hd : u.progression.step ∣ q) :
    ∃ Q : ProgressionSum, Q.length=q/u.progression.step ∧ (∀ v ∈ Q, v.progression.step=q) ∧
      ∀ x, value Q x=u.value x := by
  classical
  let p := u.progression
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  let row (i : ℕ) : AP := ⟨p.first+i*p.step,q,hq,p.length⟩
  let cut (i : ℕ) := (p.exists_intersection (row i)).choose
  have hc (i : ℕ) : (cut i).step=q ∧ (cut i).points=p.points ∩ (row i).points := by
    have hLC : p.step.lcm q=q := Nat.dvd_antisymm (Nat.lcm_dvd ⟨k,hk⟩ dvd_rfl) (Nat.dvd_lcm_right ..)
    simpa only [cut,row,hLC] using (p.exists_intersection (row i)).choose_spec
  let T (i : ℕ) : Term := ⟨u.positive,cut i⟩
  let Q := subProgressions T (range k)
  refine ⟨Q,?_,?_,?_⟩
  · rw [subProgressions_length,card_range,hk,Nat.mul_div_cancel_left _ p.step_pos]
  · intro v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact (hc i).1
  · intro x
    change value (subProgressions T (range k)) x=_
    rw [subProgressions_value]
    by_cases hx : x ∈ p.points
    · obtain ⟨a,ha,he⟩ := mem_image.mp hx
      have opp (i) (hi : i ∈ range k) : x ∈ (row i).points ↔ i=a%k := by
        constructor
        · intro hr; obtain ⟨b,_,hb⟩ := mem_image.mp hr
          have eq : (i:ℤ)+(b:ℤ)*k=a := by
            apply mul_right_cancel₀ (b := (p.step:ℤ)) (by exact_mod_cast p.step_pos.ne')
            have eq := hb.trans he.symm
            change p.first+i*p.step+(b:ℤ)*q=p.first+(a:ℤ)*p.step at eq
            rw [hk] at eq; push_cast at eq
            change _ = _ at eq; dsimp only [p] at *; linarith only [eq]
          have nat : i+b*k=a := by exact_mod_cast eq
          rw [← nat,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hi)]
        · rintro rfl
          apply mem_image.mpr
          refine ⟨a/k,mem_range.mpr ((Nat.div_le_self ..).trans_lt (mem_range.mp ha)),?_⟩
          change p.first+(a%k:ℕ)*p.step+((a/k:ℕ):ℤ)*q=x
          rw [← he,hk,Nat.cast_mul]
          have id : ((a%k:ℕ):ℤ)+(k:ℤ)*((a/k:ℕ):ℤ)=a := by exact_mod_cast Nat.mod_add_div a k
          change p.first+_+_=p.first+_; dsimp only [p] at *; linear_combination (u.progression.step:ℤ)*id
      rw [sum_eq_single (a%k)]
      · have hrow := (opp _ (mem_range.mpr (Nat.mod_lt _ hk'))).mpr rfl
        have incl := (hc (a%k)).2
        simp [T,Term.value,indicator,incl,hrow,hx,p] at *
      · intro i hi hn
        have missing : x ∉ (row i).points := mt (opp i hi).mp hn
        simp [T,Term.value,indicator,(hc i).2,missing]
      · exact fun h => (h (mem_range.mpr (Nat.mod_lt _ hk'))).elim
    · have zero (i : ℕ) : (T i).value x=0 := by simp [T,Term.value,indicator,(hc i).2,hx]
      rw [sum_eq_zero (fun i _ => zero i)]
      change x ∉ u.progression.points at hx
      simp [Term.value,indicator,hx]

theorem refine_common_step (P : ProgressionSum) (q J : ℕ) (hq : 0 < q)
    (h : ∀ u ∈ P, u.progression.step ∣ q ∧ q/u.progression.step ≤ J) :
    ∃ Q : ProgressionSum, Q.length ≤ P.length*J ∧ (∀ v ∈ Q, v.progression.step=q) ∧
      ∀ n, value Q n=value P n := by
  induction P with
  | nil => exact ⟨[],by simp,by simp,fun _ => rfl⟩
  | cons u P ih =>
    have hu := h u (by simp)
    obtain ⟨R,hR,hRs,hRv⟩ := split_term u q hq hu.1
    obtain ⟨T,hT,hTs,hTv⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨R++T,?_,fun v hv => (List.mem_append.mp hv).elim (hRs v) (hTs v),?_⟩
    · rw [List.length_append,List.length_cons,Nat.add_mul,one_mul,hR]; omega
    · intro n; change value (R++T) n=u.value n+value P n
      simpa only [value,List.map_append,List.sum_append] using congrArg₂ (·+·) (hRv n) (hTv n)

theorem spectrum_eq_of_values {P Q : ProgressionSum} (h : ∀ n,value P n=value Q n) :
    progressionSpectrum P=progressionSpectrum Q := by
  classical
  ext x
  let U := domain ∅ P ∪ domain ∅ Q
  have expand (R : ProgressionSum) (hs : domain ∅ R ⊆ U) :
      progressionSpectrum R x=∑ n ∈ U,((value R n:ℤ):ℂ)*fourier n x := by
    rw [progressionSpectrum,trigPoly_apply]
    apply sum_subset hs
    intro n _ hn; rw [value_eq_zero_outside R n (by simpa [domain] using hn)]; simp
  rw [expand P subset_union_left,expand Q subset_union_right]
  exact sum_congr rfl (fun n _ => by rw [h n])

/-- The local bound with a single common step, allowing arbitrary signs,
starting points, lengths and cancellations. -/
def CommonStepWindowLower : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ (P : ProgressionSum) (q : ℕ) (t : ℝ), P.length ≤ k → 0 < q → 1 ≤ t →
    (∀ u ∈ P, u.progression.step=q) →
    sharpConstant*max 0 (log ((activeSupport P).card/t))-C ≤
      ∫ x in frequencyWindow q t, ‖progressionSpectrum P x‖ ∂torusHaar

theorem linkedWindowLower_of_commonStep (h : CommonStepWindowLower) : LinkedWindowLower := by
  intro k _ K _
  let J := ⌈K⌉₊
  obtain ⟨C,hC⟩ := h (k*J)
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro P q t hP hq ht hterms
  obtain ⟨Q,hQ,hsteps,heq⟩ := refine_common_step P q J hq (fun u hu => by
    obtain ⟨div,hb⟩ := hterms u hu
    refine ⟨div,?_⟩
    have mul := Nat.div_mul_cancel div
    have hd : (0:ℝ) < u.progression.step := by exact_mod_cast u.progression.step_pos
    have hprod : ((q/u.progression.step:ℕ):ℝ)*u.progression.step=q := by exact_mod_cast mul
    have hh := le_of_mul_le_mul_right (hprod.le.trans hb) hd
    exact_mod_cast hh.trans (Nat.le_ceil K))
  have hs : activeSupport Q=activeSupport P := by ext n; simp only [mem_activeSupport,heq]
  have H := hC Q q t (hQ.trans (Nat.mul_le_mul_right _ hP)) hq ht hsteps
  rw [hs,spectrum_eq_of_values heq] at H
  exact (sub_le_sub_left (le_max_right 0 C) _).trans H

theorem strongLittlewood_of_commonStep (gr : PrimeGreenRuzsa) (h : CommonStepWindowLower) : StrongAsymptotic :=
  strongLittlewood_of_linked gr (linkedWindowLower_of_commonStep h)

end Littlewood
