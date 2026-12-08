module

public import Littlewood.NearMinimizers

@[expose] public section

/-! Section 4.1. The distance in Definition 2.23 is minimized over all
arithmetic progressions, including the empty one. The stability term of
Proposition 2.27 is the remaining input for Theorem 4.5. -/
noncomputable section
open MeasureTheory Finset Real
open scoped symmDiff Classical
namespace Littlewood

theorem progressionDistance_exists (A : Finset ℤ) : ∃ d : ℕ, ∃ p : AP,(A ∆ p.points).card=d :=
  ⟨_,⟨0,1,by decide,0⟩,rfl⟩

def progressionDistance (A : Finset ℤ) : ℕ := Nat.find (progressionDistance_exists A)

theorem progressionDistance_attained (A : Finset ℤ) :
    ∃ p : AP,(A ∆ p.points).card=progressionDistance A := Nat.find_spec (progressionDistance_exists A)

theorem progressionDistance_le (A : Finset ℤ) (p : AP) :
    progressionDistance A ≤ (A ∆ p.points).card := Nat.find_min' (progressionDistance_exists A) ⟨p,rfl⟩

/-- The full conclusion of Proposition 2.27 for a fixed positive coefficient. -/
def StableProgressionLower (γ : ℝ) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, ∀ (A : Finset ℤ) (P : ProgressionSum) (f : Torus → ℂ) (t : ℝ),
    MemLp f 2 torusHaar → P.length ≤ m → 1 ≤ t → (errorEnergy A P:ℝ) ≤ t →
    (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
    sharpConstant*max 0 (log ((A.card:ℝ)/t))+γ*max 0 (log ((progressionDistance A:ℝ)/t))-B ≤
      ∫ x,‖f x‖ ∂torusHaar

def StrongStability : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (A : Finset ℤ) (f : Torus → ℂ) (t : ℝ), A.Nonempty →
    MemLp f 2 torusHaar → 1 ≤ t → (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
    sharpConstant*log ((A.card:ℝ)/t)+c*log (1+(progressionDistance A:ℝ)/t)-C ≤ ∫ x,‖f x‖ ∂torusHaar

private theorem log_distance_at_scale {r t T : ℝ} (hr : 0 ≤ r) (ht : 0<t) (hT : t ≤ T) :
    log (1+r/t) ≤ log 2+log (T/t)+max 0 (log (r/T)) := by
  have hp := ht.trans_le hT
  have hratio := (one_le_div ht).mpr hT
  have h₂ : 0 < 1+r/t := by positivity
  by_cases small : r ≤ T
  · have h := log_le_log h₂ (by linarith only [div_le_div_of_nonneg_right small ht.le,hratio] : 1+r/t ≤ 2*(T/t))
    rw [log_mul (by norm_num) (div_pos hp ht).ne'] at h
    exact h.trans (le_add_of_nonneg_right (le_max_left ..))
  have rp := hp.trans (lt_of_not_ge small)
  have h := log_le_log h₂ (by linarith only [hratio,div_le_div_of_nonneg_right (le_of_not_ge small) ht.le] : 1+r/t ≤ 2*(r/t))
  rw [show 2*(r/t)=(2*(T/t))*(r/T) by field_simp,log_mul (by positivity) (div_pos rp hp).ne',log_mul (by norm_num) (div_pos hp ht).ne'] at h
  exact h.trans (add_le_add_right (le_max_right ..) _)

/-- Theorem 4.5 follows from the stability term of Proposition 2.27. -/
theorem strongStability_of_progressionStability (gr : PrimeGreenRuzsa) {γ : ℝ} (hγ : 0<γ)
    (stable : StableProgressionLower γ) : StrongStability := by
  obtain ⟨ν,C,hC,rec⟩ := excess_reconstruction gr
  obtain ⟨D,hD,low⟩ := sharp_additive_lower gr
  obtain ⟨B,structured⟩ := stable ν
  let y := 1+2*(sharpConstant+γ)
  have hy : 0 < y := by dsimp only [y]; have := sharpConstant_pos; positivity
  let H := γ*log 2+(sharpConstant+γ)*log C+B-D
  refine ⟨γ/y,D+|H|/y,div_pos hγ hy,add_pos_of_pos_of_nonneg hD (div_nonneg (abs_nonneg _) hy.le),?_⟩
  intro A f t hA hf ht he
  let n : ℝ := A.card
  let r : ℝ := progressionDistance A
  let F := ∫ x,‖f x‖ ∂torusHaar
  let w := F-sharpConstant*log (n/t)+D
  have lw := low A f t hA hf ht he
  have hw : 0 ≤ w := by change sharpConstant*log (n/t)-D ≤ F at lw; dsimp only [w]; linarith
  have near : F ≤ sharpConstant*log (n/t)+w := by dsimp only [w]; linarith
  obtain ⟨P,hP,ep⟩ := rec A f t w hA hf ht hw he near
  let T := C*exp (2*w)*t
  have ht₀ := zero_lt_one.trans_le ht
  have hCt := zero_lt_one.trans_le hC
  have hT : t ≤ T := le_mul_of_one_le_left ht₀.le (one_le_mul_of_one_le_of_one_le hC (one_le_exp (by linarith)))
  have hp := ht₀.trans_le hT
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast Finset.card_pos.mpr hA
  have scale : log (T/t)=log C+2*w := by dsimp only [T]; rw [mul_div_cancel_right₀ _ ht₀.ne',log_mul hCt.ne' (exp_pos _).ne',log_exp]
  have id : log (n/T)=log (n/t)-log (T/t) := by rw [log_div hn.ne' hp.ne',log_div hn.ne' ht₀.ne',log_div hp.ne' ht₀.ne']; ring
  have hl := structured A P f T hf hP.1 (ht.trans hT) ep (he.trans hT)
  change sharpConstant*max 0 (log (n/T))+γ*max 0 (log (r/T))-B ≤ F at hl
  have lhs := mul_le_mul_of_nonneg_left (le_max_right 0 (log (n/T))) sharpConstant_pos.le
  have rhs := mul_le_mul_of_nonneg_left (log_distance_at_scale (r := r) (Nat.cast_nonneg _) ht₀ hT) hγ.le
  have eq : w=F-sharpConstant*log (n/t)+D := rfl
  rw [id,scale] at hl lhs; rw [scale] at rhs
  have total : γ*log (1+r/t) ≤ y*w+H := by dsimp only [y,H]; linarith only [hl,lhs,rhs,eq]
  have h := (div_le_iff₀ hy).mpr (show γ*log (1+r/t) ≤ (w+|H|/y)*y by
    rw [add_mul,div_mul_cancel₀ _ hy.ne',mul_comm w]; exact total.trans (add_le_add_right (le_abs_self _) _))
  change sharpConstant*log (n/t)+(γ/y)*log (1+r/t)-(D+|H|/y) ≤ F
  rw [div_mul_eq_mul_div]; linarith only [eq,h]

/-- A closest progression can be truncated to at most |A| points with
at most twice the minimum symmetric difference. -/
theorem short_progression_distance (A : Finset ℤ) :
    ∃ p : AP,p.length ≤ A.card ∧ (A ∆ p.points).card ≤ 2*progressionDistance A := by
  obtain ⟨q,hq⟩ := progressionDistance_attained A
  let p : AP := {q with length := min A.card q.length}
  have sub : p.points ⊆ q.points := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le (min_le_right ..)),rfl⟩
  have u : A ∆ p.points ⊆ (A ∆ q.points) ∪ (q.points \ p.points) := by
    intro x hx; rw [mem_union,mem_symmDiff,mem_sdiff]; rcases mem_symmDiff.mp hx with h|h
    · by_cases hq : x ∈ q.points
      · exact Or.inr ⟨hq,h.2⟩
      · exact Or.inl (Or.inl ⟨h.1,hq⟩)
    · exact Or.inl (Or.inr ⟨sub h.1,h.2⟩)
  have v : q.points \ A ⊆ A ∆ q.points := fun x hx => mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hx))
  have hl := (le_card_sdiff A q.points).trans (card_le_card v)
  have hn := (card_le_card u).trans (card_union_le ..)
  rw [card_sdiff_of_subset sub,q.card_points,p.card_points,hq] at hn
  rw [q.card_points,hq] at hl
  refine ⟨p,min_le_left ..,?_⟩
  change _ ≤ _ + (q.length-min A.card q.length) at hn
  omega

/-- Corollary 4.6, with all quantifiers and the length cap, from Theorem 4.5. -/
theorem single_progression_of_strongStability (hs : StrongStability) :
    ∃ C : ℝ, 0<C ∧ ∀ (A : Finset ℤ) (w : ℝ),A.Nonempty → 0 ≤ w →
      fourierL1 A ≤ fourierL1 (interval A.card)+w →
      ∃ p : AP,p.length ≤ A.card ∧ ((A ∆ p.points).card:ℝ) ≤ C*exp (C*w) := by
  obtain ⟨c,D,hc,_,stab⟩ := hs
  let B := sharpConstant*(1+log 2)+6
  let C := max (2*exp ((B+D)/c)) (1/c)
  have h₁ : 2*exp ((B+D)/c) ≤ C := le_max_left .. 
  have h₂ : 1/c ≤ C := le_max_right ..
  refine ⟨C,(by positivity : 0<1/c).trans_le h₂,?_⟩
  intro A w hA hw hm
  let q : AP := ⟨0,1,by decide,A.card⟩
  have up := (abs_le.mp (progression_log_asymptotic q (Finset.card_pos.mpr hA))).2
  change fourierL1 (interval A.card)-sharpConstant*log A.card ≤ B at up
  have low := stab A (positiveSum A) 1 hA (cm_l2 _) le_rfl (by simp)
  rw [mass_positiveSum,div_one,div_one] at low
  let r : ℝ := progressionDistance A
  have e : log (1+r) ≤ (B+D)/c+(1/c)*w := by
    rw [one_div,mul_comm c⁻¹ w,← div_eq_mul_inv,← add_div]
    apply (le_div_iff₀ hc).mpr
    change sharpConstant*log A.card+c*log (1+r)-D ≤ fourierL1 A at low
    linarith only [hm,low,up]
  have hp : 0 < 1+r := by have : 0 ≤ r := Nat.cast_nonneg _; linarith
  have eb := (log_le_iff_le_exp hp).mp e
  rw [exp_add] at eb
  obtain ⟨p,hl,hd⟩ := short_progression_distance A
  refine ⟨p,hl,?_⟩
  have cast : ((A ∆ p.points).card:ℝ) ≤ 2*r := by dsimp only [r]; exact_mod_cast hd
  apply cast.trans
  have eb' : r ≤ exp ((B+D)/c)*exp ((1/c)*w) := by linarith only [eb]
  calc
    _ ≤ 2*(exp ((B+D)/c)*exp ((1/c)*w)) := mul_le_mul_of_nonneg_left eb' (by norm_num)
    _ = (2*exp ((B+D)/c))*exp ((1/c)*w) := (mul_assoc ..).symm
    _ ≤ C*exp (C*w) := mul_le_mul h₁ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ hw)) (exp_pos _).le (le_trans (by positivity) h₁)

end Littlewood
