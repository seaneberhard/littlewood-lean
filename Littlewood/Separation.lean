module

public import Littlewood.ClassSums

@[expose] public section

/-! The controlled class sums and translate-uniform separation of their
positive integral dilates in Lemma 3.10. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood
namespace ThickProgression

private theorem rank_sum_bound (qs : List ThickProgression) (J : ℕ)
    (h : ∀ q ∈ qs, q.steps.length ≤ J) :
    (qs.map fun q => q.steps.length).sum ≤ qs.length*J := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have hh := ih (fun p hp => h p (by simp [hp]))
    have := h q (by simp); omega

theorem classSum_controlled (J D k : ℕ) :
    ∃ K : ℕ, ∀ (P : ThickProgression) (qs : List ThickProgression) (t : ℝ),
      0 ≤ t → P.controlled J t → 0 < torusHaar.real P.carrier → qs.length ≤ k →
      (∀ q ∈ qs, q.steps.length ≤ J ∧ torusHaar.real (q.carrier+P.carrier) ≤ D*torusHaar.real P.carrier) →
      (classSum P qs).controlled K t := by
  let C := max 1 (D*(2^(J+1))^2)
  refine ⟨max (J+k*J) (C^k*J),?_⟩
  intro P qs t ht hP hpos hk hqs
  obtain ⟨F,hF,hcover⟩ := classSum_cover P qs D hpos (fun q hq => (hqs q hq).2)
  have hcount : F.card ≤ C^k := by
    have hpow : 2^(P.steps.length+1) ≤ (2:ℕ)^(J+1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hP.1 1)
    exact hF.trans ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left D (Nat.pow_le_pow_left hpow 2)).trans (le_max_right ..)) _).trans
      (Nat.pow_le_pow_right (show 0 < C from lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)) hk))
  constructor
  · rw [classSum_rank]
    exact (Nat.add_le_add hP.1 ((rank_sum_bound qs J fun q hq => (hqs q hq).1).trans (Nat.mul_le_mul_right J hk))).trans (le_max_left ..)
  · have hm := mul_le_mul_of_nonneg_left ((measureReal_mono hcover).trans (finite_translates_volume F _)) ht
    have hs : t*torusHaar.real (classSum P qs).carrier ≤ (C^k*J:ℕ) := by
      push_cast
      calc
        _ ≤ _ := hm
        _ = (F.card:ℝ)*(t*torusHaar.real P.carrier) := by ring
        _ ≤ _ := mul_le_mul (by exact_mod_cast hcount) hP.2 (mul_nonneg ht measureReal_nonneg) (by positivity)
    exact hs.trans (by exact_mod_cast le_max_right (J+k*J) (C^k*J))

/-- j is an offset: dilate P 0 = P, dilate P 1 = P+P, and so on. -/
def dilate (P : ThickProgression) (j : ℕ) := classSum P (List.replicate j P)

theorem dilate_succ (P : ThickProgression) (j : ℕ) :
    (P.dilate (j+1)).carrier = P.carrier+(P.dilate j).carrier := by
  simp [dilate,List.replicate_succ,classSum,carrier_join]

theorem dilate_controlled (J j : ℕ) : ∃ K : ℕ, ∀ (P : ThickProgression) (t : ℝ),
    0 ≤ t → P.controlled J t → 0 < torusHaar.real P.carrier → (P.dilate j).controlled K t := by
  obtain ⟨K,hK⟩ := classSum_controlled J (2^(J+1)) j
  refine ⟨K,fun P t ht hp hpos => hK P (List.replicate j P) t ht hp hpos (by simp) ?_⟩
  intro q hq
  have hqP : q = P := (List.mem_replicate.mp hq).2
  subst q
  refine ⟨hp.1,P.doubling.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)⟩
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hp.1 1)

end ThickProgression

/-- Common-scale volumes of two controlled class sums which diverge when
added force their fixed positive dilates to have negligible overlap,
uniformly in the translate. -/
theorem dilate_separation (P Q : ℕ → ThickProgression) (t : ℕ → ℝ) {J : ℕ}
    (ht : ∀ n, 0 ≤ t n) (hc : ∀ n, (P n).controlled J (t n) ∧ (Q n).controlled J (t n))
    (hp : ∀ n, 0 < torusHaar.real (P n).carrier ∧ 0 < torusHaar.real (Q n).carrier)
    (hcross : Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop)
    (j k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ θ : Torus,
      t n*torusHaar.real (((P n).dilate j).carrier ∩ translateSet θ ((Q n).dilate k).carrier) < ε := by
  obtain ⟨I,hI⟩ := ThickProgression.dilate_controlled J (j+1)
  obtain ⟨K,hK⟩ := ThickProgression.dilate_controlled J (k+1)
  apply uniform_overlap_decay t (fun n => (P n).carrier) (fun n => (Q n).carrier)
    (fun n => ((P n).dilate j).carrier) (fun n => ((Q n).dilate k).carrier) (C := I) (D := K) ht
    (fun n => ⟨(P n).compact_carrier,(Q n).compact_carrier,((P n).dilate j).compact_carrier,((Q n).dilate k).compact_carrier⟩) _ _ _ ε hε
  · apply Filter.Eventually.of_forall; intro n
    simpa only [ThickProgression.sub_carriers,← ThickProgression.dilate_succ] using (hI (P n) _ (ht n) (hc n).1 (hp n).1).2
  · apply Filter.Eventually.of_forall; intro n
    rw [ThickProgression.sub_carriers,add_comm,← ThickProgression.dilate_succ]
    exact (hK (Q n) _ (ht n) (hc n).2 (hp n).2).2
  · simpa only [ThickProgression.sub_carriers] using hcross

/-- Passage from bounded rescaled pair volumes inside a class to a common
rank and volume bound on its sum. All the bounds are eventual. -/
theorem controlled_class_sum (P : ℕ → ThickProgression) (qs : ℕ → List ThickProgression)
    (t : ℕ → ℝ) {J k : ℕ} {B c : ℝ} (hc : 0 < c) (ht : ∀ n, 0 < t n)
    (hP : ∀ᶠ n in atTop, (P n).controlled J (t n) ∧ c ≤ t n*torusHaar.real (P n).carrier)
    (hqs : ∀ᶠ n in atTop, (qs n).length ≤ k ∧ ∀ q ∈ qs n, q.steps.length ≤ J ∧
      t n*torusHaar.real (q.carrier+(P n).carrier) ≤ B) :
    ∃ K : ℕ, ∀ᶠ n in atTop, (ThickProgression.classSum (P n) (qs n)).controlled K (t n) := by
  let D := ⌈B/c⌉₊
  obtain ⟨K,hK⟩ := ThickProgression.classSum_controlled J D k
  refine ⟨K,?_⟩
  filter_upwards [hP,hqs] with n hn hq
  have hp : 0 < torusHaar.real (P n).carrier :=
    pos_of_mul_pos_right (hc.trans_le hn.2) (ht n).le
  apply hK _ _ _ (ht n).le hn.1 hp hq.1
  intro q hq'
  refine ⟨(hq.2 q hq').1,?_⟩
  apply (mul_le_mul_iff_right₀ (ht n)).mp
  have hdc : B ≤ D*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  nlinarith only [(hq.2 q hq').2,hdc,mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg D)]

/-- Distinct representative classes give the cross-divergence hypothesis
of dilate_separation for their *whole* class sums. -/
theorem cross_diverges_of_members (R S P Q : ℕ → ThickProgression) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hm : ∀ n, (R n).carrier ⊆ (P n).carrier ∧ (S n).carrier ⊆ (Q n).carrier)
    (hl : Tendsto (fun n => ENNReal.ofReal (t n)*torusHaar ((R n).carrier+(S n).carrier)) atTop (nhds ⊤)) :
    Tendsto (fun n => t n*torusHaar.real ((P n).carrier+(Q n).carrier)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hl.eventually_const_lt (ENNReal.ofReal_lt_top (r := b))] with n h
  have hn : b ≤ t n*torusHaar.real ((R n).carrier+(S n).carrier) := by
    by_contra! hh
    have hle := ENNReal.ofReal_le_ofReal hh.le
    rw [ENNReal.ofReal_mul (ht n),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle
    exact (not_le_of_gt h) hle
  exact hn.trans (mul_le_mul_of_nonneg_left (measureReal_mono (add_subset_add (hm n).1 (hm n).2)) (ht n))

end Littlewood
