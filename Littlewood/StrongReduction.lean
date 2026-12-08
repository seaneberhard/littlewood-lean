module

public import Littlewood.LinkedWindows
public import Littlewood.InverseTheorem

@[expose] public section

/-! Combine the linked-class windows to derive the asymptotic strong
Littlewood theorem from the one-class estimate of Lemma 2.25. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

/-- The linked-class proof retains all the local gains and one half of the
leading coefficient on each class other than the largest. -/
theorem progression_class_budget (gain : ProgressionSum → ℝ → ℝ)
    (localBound : ∀ k : ℕ,1 ≤ k → ∀ R : ℝ,1 ≤ R → ∃ C : ℝ,0 ≤ C ∧
      ∀ (P : ProgressionSum) (q : ℕ) (t : ℝ),P.length ≤ k → 0<q → 1 ≤ t →
      (∀ u ∈ P,u.progression.step ∣ q ∧ (q:ℝ) ≤ R*u.progression.step) →
      sharpConstant*max 0 (log ((activeSupport P).card/t))+gain P t-C ≤
        ∫ x in frequencyWindow q t,‖progressionSpectrum P x‖ ∂torusHaar)
    (m : ℕ) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ (A : Finset ℤ) (P : ProgressionSum) (f : Torus → ℂ) (t : ℝ),
      MemLp f 2 torusHaar → P.length ≤ m → 1 ≤ t → (errorEnergy A P:ℝ) ≤ t →
      (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t → t < (A.card:ℝ) →
      let Q := subProgressions (fun i : Fin P.length => (P.get i))
      ∃ (I : Finset (Finset (Fin P.length))) (w : Finset (Fin P.length)),w ∈ I ∧ I.card ≤ m+1 ∧
        (∀ x,∑ i ∈ I,value (Q i) x=value P x) ∧
        sharpConstant*max 0 (log ((A.card:ℝ)/t))+(∑ i ∈ I,gain (Q i) t)+
          (sharpConstant/2)*(∑ i ∈ I.erase w,max 0 (log ((activeSupport (Q i)).card/t)))-D ≤
          ∫ x,‖f x‖ ∂torusHaar := by
  classical
  let k := m+1
  let r := (k:ℝ)
  let c := sharpConstant
  let Λ := 1+2*(r+1)*r^2/c
  have hc : 0 < c := sharpConstant_pos
  have hk : 1 ≤ k := Nat.le_add_left 1 m
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hk
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hΛ : 1 ≤ Λ := by
    apply le_add_of_nonneg_right
    positivity
  have hΛ₀ := zero_lt_one.trans_le hΛ
  let B := r^2*(r+1+log r/Λ)
  let δ := r^2/Λ
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (add_nonneg (by linarith) (div_nonneg (log_nonneg hr) hΛ₀.le))
  have hδ : 0 ≤ δ := div_nonneg (sq_nonneg _) hΛ₀.le
  have hab : (r+1)*δ ≤ c/2 := by
    rw [show (r+1)*δ = ((r+1)*r^2)/Λ by dsimp [δ]; ring]
    apply (div_le_iff₀ hΛ₀).mpr
    rw [show c/2*Λ=c/2+(r+1)*r^2 by dsimp only [Λ]; field_simp [hc.ne']]
    linarith only [hc]
  obtain ⟨C,hC,hlocal⟩ := localBound k hk (Λ^k) (one_le_pow₀ hΛ)
  let D := r*C+r^2*B+c*log (r+1)+2*sqrt r
  have hD : 0 ≤ D := by
    have hlog : 0 ≤ log (r+1) := log_nonneg (by linarith)
    dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro A P f t hf hP ht he hfA hlarge
  have ht₀ := zero_lt_one.trans_le ht
  let T (i : Fin P.length) := (P.get i)
  let d (i : Fin P.length) := (T i).progression.step
  let I := linkedClasses d Λ
  let Q (S : Finset (Fin P.length)) := subProgressions T S
  let n (S : Finset (Fin P.length)) := ((activeSupport (Q S)).card:ℝ)
  let L (S : Finset (Fin P.length)) := max 0 (log (n S/t))
  let q (S : Finset (Fin P.length)) := S.lcm d
  let U (S : Finset (Fin P.length)) := frequencyWindow (q S) t
  let V := ⋃ S ∈ I, U S
  let F (S : Finset (Fin P.length)) := progressionSpectrum (Q S)
  let M (S : Finset (Fin P.length)) := ∫ x in U S, ‖F S x‖ ∂torusHaar
  let E (S J : Finset (Fin P.length)) := ∫ x in V, min ‖F S x‖ ‖F J x‖ ∂torusHaar
  have hPk : P.length ≤ k := hP.trans (Nat.le_succ _)
  have hcard (S : Finset (Fin P.length)) : S.card ≤ k := (show _ ≤ P.length by simpa using card_le_univ S).trans hPk
  have hI : I.card ≤ k := (card_image_le.trans (show univ.card ≤ k from hcard univ))
  have hIr : (I.card:ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hI
  have hq (S : Finset (Fin P.length)) : 0 < q S := Nat.pos_of_ne_zero fun hz => by
    obtain ⟨i,_,h⟩ := Finset.lcm_eq_zero_iff.mp hz
    exact (T i).progression.step_pos.ne' h
  have hvol : torusHaar.real V ≤ r/t := by
    apply (measureReal_biUnion_finset_le I U).trans ((sum_le_sum fun S _ => frequencyWindow_mass (hq S) ht₀).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one_div]; exact div_le_div_of_nonneg_right hIr ht₀.le
  have hm (S) (hS : S ∈ I) : c*L S+gain (Q S) t-C ≤ M S := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    apply hlocal
    · exact (subProgressions_length ..).le.trans (hcard _)
    · exact hq _
    · exact ht
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      have hj' : j ∈ stepClass d Λ i := mem_toList.mp hj
      refine ⟨dvd_lcm hj',?_⟩
      have top := (linked_class_modulus d (fun a => (T a).progression.step_pos) hΛ i).1 j hj'
      exact top.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ ((Nat.sub_le ..).trans (hcard _))) (Nat.cast_nonneg _))
  have hp (S) (hS : S ∈ I) (J) (hJ : J ∈ I) (hdiff : S ≠ J) : E S J ≤ B+δ*min (L S) (L J) := by
    apply linked_pair_loss T S J V hr ht hΛ₀ hvol (by dsimp only [r]; exact_mod_cast hcard S) (by dsimp only [r]; exact_mod_cast hcard J)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    obtain ⟨j,_,rfl⟩ := mem_image.mp hJ
    intro a ha b hb
    apply ((linked_class_modulus d (fun a => (T a).progression.step_pos) hΛ i).2 a ha b _).le
    intro hin
    exact hdiff (((stepClass_eq_iff ..).mpr hin).symm.trans ((stepClass_eq_iff ..).mpr hb))
  have hs (x : Torus) : ∑ S ∈ I, F S x = progressionSpectrum P x := by
    rw [progressionSpectrum_terms]
    exact (sum_congr rfl (fun S _ => subProgressions_spectrum T S x)).trans (linkedClasses_sum d Λ (fun i => termSpectrum (T i) x))
  have hh := add_class_windows I (fun S x => F S x) (fun S => (F S).continuous) V U
    (fun S hS x hx => Set.mem_iUnion₂.mpr ⟨S,hS,hx⟩)
  simp_rw [hs] at hh
  have cover : (A.card:ℝ) ≤ t+∑ S ∈ I, n S := by
    have h := support_card_cover A P Λ
    have h' : (A.card:ℝ) ≤ (errorEnergy A P:ℝ) + ∑ S ∈ I, n S := by
      dsimp only [I,n,Q,d,T]; exact_mod_cast h
    linarith
  have nonempty : I.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    exact (not_le_of_gt hlarge) (by simpa only [h,sum_empty,add_zero] using cover)
  obtain ⟨w,hw,hmax⟩ := I.exists_max_image n nonempty
  have hN : (A.card:ℝ) ≤ t+r*n w := by
    apply cover.trans (add_le_add_right _ _)
    exact (sum_le_sum fun S hS => hmax S hS).trans (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hIr (Nat.cast_nonneg _))
  have hl := card_log_class_bound ht₀ (ht₀.trans hlarge) hr₀ (Nat.cast_nonneg _) hN
  have split (x : ℤ) : ∑ S ∈ I,value (Q S) x=value P x := by
    exact (sum_congr rfl (fun S _ => subProgressions_value T S x)).trans
      ((linkedClasses_sum d Λ (fun i => (T i).value x)).trans (Fin.sum_univ_fun_getElem P (fun u => u.value x)))
  refine ⟨I,w,hw,hI,split,?_⟩
  have absorb := (mul_le_mul_of_nonneg_right (add_le_add_left hIr 1) hδ).trans hab
  have hd := distinguished_class_surplus I hw L M (fun S => gain (Q S) t) E hB hδ
    (fun S _ => le_max_left ..) hm hp hh (β := c/2) (by linarith only [absorb])
  have hcompare := progression_window_comparison A P V f hf ht₀ hvol he hfA
  have c1 := mul_le_mul_of_nonneg_right hIr hC
  have c2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hIr 2) hB
  rw [max_eq_right (log_nonneg ((one_le_div ht₀).mpr hlarge.le))]
  change c*log _+(∑ S ∈ I,gain (Q S) t)+(c/2)*(∑ S ∈ I.erase w,L S)-D ≤ _
  change log _ ≤ log (r+1)+L w at hl
  dsimp only [D]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,c1,c2,hd,hcompare]

/-- Proposition 2.27 without its stability term, for arbitrary L² data,
assuming only the corresponding single-window bound. -/
theorem progression_lower_of_linked_windows (localBound : LinkedWindowLower) (m : ℕ) :
    ∃ D : ℝ, ∀ (A : Finset ℤ) (P : ProgressionSum) (f : Torus → ℂ) (t : ℝ),
      MemLp f 2 torusHaar → P.length ≤ m → 1 ≤ t → (errorEnergy A P:ℝ) ≤ t →
      (∫ x, ‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
      sharpConstant * max 0 (log ((A.card:ℝ)/t))-D ≤ ∫ x, ‖f x‖ ∂torusHaar := by
  classical
  obtain ⟨D,nn,cert⟩ := progression_class_budget (fun _ _ => 0) (fun k hk R hr => by
    obtain ⟨C,hC,h⟩ := localBound k hk R hr
    exact ⟨C,hC,fun P q t hP hq ht terms => by simpa only [add_zero] using h P q t hP hq ht terms⟩) m
  refine ⟨D,?_⟩; intro A P f t hf hP ht he hfA
  have tp := zero_lt_one.trans_le ht
  by_cases small : (A.card:ℝ) ≤ t
  · have l := log_nonpos (div_nonneg (Nat.cast_nonneg _) tp.le) ((div_le_one tp).mpr small)
    rw [max_eq_left l,mul_zero]; exact (by linarith only [nn] : 0-D ≤ 0).trans (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨I,w,_,_,_,mass⟩ := cert A P f t hf hP ht he hfA (lt_of_not_ge small)
  simp only [sum_const_zero,add_zero] at mass
  have nonneg := mul_nonneg (div_nonneg sharpConstant_pos.le (by norm_num) : 0 ≤ sharpConstant/2)
    (sum_nonneg (s := I.erase w) (fun i _ => le_max_left 0 (log ((activeSupport (subProgressions (fun j : Fin P.length => (P.get j)) i)).card/t))))
  linarith only [mass,nonneg]

theorem progressionLower_of_linked (h : LinkedWindowLower) : ProgressionLower := by
  intro m
  obtain ⟨C,hC⟩ := progression_lower_of_linked_windows h m
  refine ⟨C,?_⟩
  intro A P t _ hP ht he
  have hf := (positiveSum A).continuous.memLp_of_hasCompactSupport (μ := torusHaar) (p := 2) (HasCompactSupport.of_compactSpace _)
  have bound := hC A P (positiveSum A) t hf hP ht he (by simpa using zero_le_one.trans ht)
  rw [mass_positiveSum] at bound
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_right ..) sharpConstant_pos.le) _).trans bound

/-- Green–Ruzsa and the single-class case of Lemma 2.25 suffice for
Conjecture 1.1. -/
theorem strongLittlewood_of_linked (gr : PrimeGreenRuzsa) (h : LinkedWindowLower) : StrongAsymptotic :=
  strongLittlewood_of_greenRuzsa gr (progressionLower_of_linked h)

end Littlewood
