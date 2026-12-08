module

public import Littlewood.SharpAdditive
public import Littlewood.DirichletAsymptotic

@[expose] public section

/-! Reconstruction for a set whose Fourier norm lies a bounded additive
amount above the interval norm. Both the number of terms and the error
bound are uniform in the cardinality of the set. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

/-- At any Fourier error scale t, an additive excess w above the sharp
logarithmic term costs at most a constant times t exp(2w) in reconstruction. -/
theorem excess_reconstruction (gr : PrimeGreenRuzsa) :
    ∃ ν : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Finset ℤ) (f : Torus → ℂ) (t w : ℝ),
      A.Nonempty → MemLp f 2 torusHaar → 1 ≤ t → 0 ≤ w →
      (∫ x,‖positiveSum A x-f x‖^2 ∂torusHaar) ≤ t →
      (∫ x,‖f x‖ ∂torusHaar) ≤ sharpConstant*log ((A.card:ℝ)/t)+w →
      ∃ P : ProgressionSum, admissible A.card ν P ∧ (errorEnergy A P:ℝ) ≤ C*exp (2*w)*t := by
  obtain ⟨ν,hv,rec⟩ := generalReconstruction_of_primeGreenRuzsa gr 200 (by norm_num)
  obtain ⟨D,hD,low⟩ := sharp_additive_lower gr
  let v : ℝ := ν
  have hv₁ : 1 ≤ v := by dsimp only [v]; exact_mod_cast (by omega : 1 ≤ ν)
  have hv₀ := zero_lt_one.trans_le hv₁
  refine ⟨ν,exp (1+2*D)*v^4,one_le_mul_of_one_le_of_one_le (one_le_exp (by linarith)) (one_le_pow₀ hv₁),?_⟩
  intro A f t w hA hf ht hw he hmass
  let g := hf.aestronglyMeasurable.mk f
  have ae : f =ᵐ[torusHaar] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq ae
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have fit : (∫ x,‖positiveSum A x-g x‖^2 ∂torusHaar) ≤ t :=
    (integral_congr_ae (ae.symm.mono fun _ e => by simp only [e])).le.trans he
  let S := D+w
  have hS : 0 ≤ 2*S := by dsimp only [S]; linarith
  let T := exp (1+2*S)*v^4*t
  have ht₀ := zero_lt_one.trans_le ht
  have hT : t ≤ T := le_mul_of_one_le_left ht₀.le
    (one_le_mul_of_one_le_of_one_le (one_le_exp (by linarith)) (one_le_pow₀ hv₁))
  have near : (∫ x,‖g x‖ ∂torusHaar) ≤ sharpConstant*log ((A.card:ℝ)/t)-D+S := by
    have em : (∫ x,‖g x‖ ∂torusHaar)=∫ x,‖f x‖ ∂torusHaar := integral_congr_ae (ae.symm.mono fun _ e => by simp only [e])
    rw [em]; dsimp only [S]; linarith only [hmass]
  have localB : LocalDeficitBound A D t := fun g u hg hu he => low A g u hA hg (by linarith) he
  have clip (r : ℝ) (hr : t ≤ r) : clippedMass g r ≤ 1+2*S+log (r/t) := by
    linarith only [clippedMass_of_excess A hA g hg ht₀ fit near localB hr]
  have mass := kernel_window_with_excess g hg hm hS ht₀ hT clip
  have integ := (integrable_kernel_prod (μ := torusHaar) g hm (hg.integrable (by norm_num))).integral_prod_right
  have locI : IntegrableOn (circleDensity g) (Icc t T) volume :=
    IntegrableOn.mono_set (μ := volume) (s := Icc t T) (t := Ioi 0) (f := circleDensity g) integ (fun _ h => ht₀.trans_le h.1)
  obtain ⟨s,hs,hvs,good⟩ := good_local_scale_with_excess (circleDensity g) (fun _ => integral_nonneg (fun _ => kernel_nonneg ..))
    hS ht₀ hv₁ locI mass
  have err := fit.trans ((le_div_iff₀ hv₀).mpr (by simpa only [mul_comm t v] using hs))
  obtain ⟨P,hP,heP⟩ := rec A g s hA hg ((le_mul_of_one_le_right hv₀.le ht).trans hs) err good
  refine ⟨P,hP,(heP.trans hvs).trans_eq ?_⟩
  dsimp only [S]; rw [show 1+2*(D+w)=(1+2*D)+2*w by ring,exp_add]; ring

/-- The squared integer error is at most C exp(2w), with an absolute
number of signed progressions, for excess w above the interval norm. -/
theorem near_minimizer_reconstruction (gr : PrimeGreenRuzsa) :
    ∃ ν : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (w : ℝ), A.Nonempty → 0 ≤ w →
      fourierL1 A ≤ fourierL1 (interval A.card)+w →
      ∃ P : ProgressionSum, admissible A.card ν P ∧ (errorEnergy A P:ℝ) ≤ C*exp (2*w) := by
  obtain ⟨ν,C,hC,rec⟩ := excess_reconstruction gr
  let B := sharpConstant*(1+log 2)+6
  have hB : 0 ≤ B := by
    dsimp only [B]; have hc := sharpConstant_pos; have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity
  refine ⟨ν,C*exp (2*B),mul_pos (zero_lt_one.trans_le hC) (exp_pos _),?_⟩
  intro A w hA hw hmass
  let p : AP := ⟨0,1,by decide,A.card⟩
  have up := (abs_le.mp (progression_log_asymptotic p (Finset.card_pos.mpr hA))).2
  change fourierL1 (interval A.card)-sharpConstant*log A.card ≤ B at up
  have h : (∫ x,‖positiveSum A x‖ ∂torusHaar) ≤ sharpConstant*log ((A.card:ℝ)/1)+(B+w) := by
    rw [div_one,mass_positiveSum]; linarith only [up,hmass]
  obtain ⟨P,hP,he⟩ := rec A (positiveSum A) 1 (B+w) hA (cm_l2 _) le_rfl (add_nonneg hB hw) (by simp) h
  refine ⟨P,hP,he.trans_eq ?_⟩
  rw [mul_one,mul_add,exp_add]; ring

/-- Repair an integer-valued approximation using at most its squared
error many signed singletons. -/
theorem exact_singleton_repair (A : Finset ℤ) (P : ProgressionSum) :
    ∃ Q : ProgressionSum, (Q.length:ℤ) ≤ errorEnergy A P ∧
      (∀ u ∈ Q,u.progression.length=1) ∧ ∀ x, value (P++Q) x=indicator A x := by
  classical
  let b (x : ℤ) := indicator A x-value P x
  let t (x : ℤ) : Term := ⟨decide (0 ≤ b x),⟨x,1,by decide,1⟩⟩
  let row (x : ℤ) := List.replicate (b x).natAbs (t x)
  let S := domain A P
  refine ⟨S.toList.flatMap row,?_,?_,?_⟩
  · have len : (S.toList.flatMap row).length=∑ x ∈ S,(b x).natAbs := by simp [row,List.length_flatMap,Function.comp_def]
    rw [len, Nat.cast_sum]; apply Finset.sum_le_sum; intro x _
    rw [Int.natCast_natAbs]
    have h := abs_nonneg (b x)
    rcases (show |b x|=0 ∨ 1 ≤ |b x| by omega) with he|he
    · rw [he]; exact sq_nonneg _
    · simpa only [← sq,sq_abs,one_mul] using mul_le_mul_of_nonneg_right he h
  · intro u hu; obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hu
    rw [(List.mem_replicate.mp hx).2]
  intro x
  have single (y : ℤ) : value (row y) x=if y=x then b y else 0 := by
    by_cases eq : y=x
    · subst y; by_cases h : 0 ≤ b x
      · simp [row,t,value,Term.value,AP.points,indicator,h,Int.natCast_natAbs,abs_of_nonneg h,nsmul_eq_mul]
      · simp [row,t,value,Term.value,AP.points,indicator,h,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),nsmul_eq_mul]
    · simp [row,t,value,Term.value,AP.points,indicator,eq,Ne.symm eq]
  have join (l : List ℤ) : value (l.flatMap row) x=(l.map (fun y => if y=x then b y else 0)).sum := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons,show value (row y++l.flatMap row) x=value (row y) x+value (l.flatMap row) x by simp [value],single,ih]; rfl
  rw [show value (P++S.toList.flatMap row) x=value P x+value (S.toList.flatMap row) x by simp [value],join,Finset.sum_map_toList]
  by_cases hx : x ∈ S
  · simp [hx,b]
  · have ha : indicator A x=value P x := by
      by_contra hn; exact hx (Finset.mem_filter.mp (mem_exceptions_iff.mpr hn)).1
    simp [hx,ha]

/-- At fixed excess, an absolute (in N) number of signed progressions
represents the indicator exactly. -/
theorem near_minimizer_exact (gr : PrimeGreenRuzsa) (w : ℝ) (hw : 0 ≤ w) :
    ∃ m : ℕ, ∀ A : Finset ℤ, A.Nonempty → fourierL1 A ≤ fourierL1 (interval A.card)+w →
      ∃ P : ProgressionSum, admissible A.card m P ∧ ∀ x,value P x=indicator A x := by
  obtain ⟨ν,C,_,rec⟩ := near_minimizer_reconstruction gr
  obtain ⟨k,hk⟩ := exists_nat_ge (C*exp (2*w))
  refine ⟨ν+k,?_⟩; intro A hA hm
  obtain ⟨P,hp,he⟩ := rec A w hA hw hm
  obtain ⟨Q,hQ,hsing,exactQ⟩ := exact_singleton_repair A P
  have hlen : Q.length ≤ k := by
    have hh : (Q.length:ℝ) ≤ (errorEnergy A P:ℝ) := by exact_mod_cast hQ
    exact_mod_cast hh.trans (he.trans hk)
  refine ⟨P++Q,⟨by simpa using Nat.add_le_add hp.1 hlen,?_⟩,exactQ⟩
  intro u hu; rcases List.mem_append.mp hu with hu|hu
  · exact hp.2 u hu
  · rw [hsing u hu]; exact Finset.card_pos.mpr hA

/-- To prove the full gap it suffices to prove it for exactly represented
indicators of one fixed bounded complexity. -/
theorem exact_gap_reduction (gr : PrimeGreenRuzsa) :
    ∃ m : ℕ, ExactGap ↔
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ∀ A : Finset ℤ,n ≤ A.card → ¬IsProgression A →
        (∃ P : ProgressionSum, admissible A.card m P ∧ ∀ x,value P x=indicator A x) →
        fourierL1 (interval A.card)+ξ ≤ fourierL1 A := by
  obtain ⟨m,rec⟩ := near_minimizer_exact gr 1 zero_le_one
  refine ⟨m,?_,?_⟩
  · rintro ⟨ξ,hξ,n,h⟩; exact ⟨ξ,hξ,n,fun A hn hA _ => h A hn hA⟩
  · rintro ⟨ξ,hξ,n,h⟩
    refine ⟨min ξ 1,lt_min hξ zero_lt_one,max 1 n,?_⟩
    intro A hn hA
    by_cases hm : fourierL1 A ≤ fourierL1 (interval A.card)+1
    · exact (add_le_add_right (min_le_left ..) _).trans (h A ((le_max_right ..).trans hn) hA
        (rec A (Finset.card_pos.mp ((le_max_left ..).trans hn)) hm))
    · exact (add_le_add_right (min_le_right ..) _).trans (le_of_not_ge hm)

end Littlewood
