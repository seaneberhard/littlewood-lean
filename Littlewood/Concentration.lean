module

public import Littlewood.ThickPacking
public import Littlewood.AdditiveEnergy

@[expose] public section

/-! Lemma 3.7 with Proposition 2.10 as an explicit hypothesis. -/
noncomputable section
open MeasureTheory Set Filter
namespace Littlewood

/-- The continuous inverse-additive-energy theorem (Proposition 2.10).
One common integer J bounds the rank and the product of t with the volume. -/
def ThickInverse : Prop :=
  ∀ a Λ : ℝ, 0 < a → 0 < Λ → ∃ (c T : ℝ) (J : ℕ), 0 < c ∧ ∀ t : ℝ, T ≤ t → 0 < t →
    ∀ E : Set Torus, MeasurableSet E → torusHaar.real E ≤ Λ/t → a/t^3 ≤ additiveEnergy E →
      ∃ Q : ThickProgression, Q.controlled J t ∧ c/t ≤ torusHaar.real (Q.carrier ∩ E)

def remainder (qs : List ThickProgression) (Y : Torus → ℂ) := (covered qs)ᶜ.indicator Y

theorem support_remainder (qs : List ThickProgression) (Y : Torus → ℂ) :
    Function.support (remainder qs Y) = Function.support Y \ covered qs := by
  ext x
  by_cases hx : x ∈ covered qs <;> simp [Function.mem_support,remainder,hx]

theorem EnergyPacking.volume_bound {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) {U t κ : ℝ}
    (hbound : ∀ x, ‖Y x‖ ≤ U*t) {qs : List ThickProgression} {J : ℕ}
    (h : EnergyPacking Y t κ J qs) (q : ThickProgression) (hq : q ∈ qs) :
    κ*t ≤ (U*t)^2*torusHaar.real q.carrier := by
  induction qs with
  | nil => simp at hq
  | cons Q qs ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · apply h.2.1.trans
      apply (setIntegral_mono_set ((hY.integrable_norm_pow (p := 2) (by decide)).integrableOn)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (diff_subset : q.carrier \ covered qs ⊆ q.carrier))).trans
      calc
        _ ≤ ∫ _ in q.carrier, (U*t)^2 ∂torusHaar := by
          apply setIntegral_mono_on ((hY.integrable_norm_pow (p := 2) (by decide)).integrableOn)
            (integrable_const _) q.compact_carrier.measurableSet
          intro x _; exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
        _ = _ := by simp [mul_comm,smul_eq_mul]
    · exact ih h.2.2 hq

private theorem capture_cost {Y : Torus → ℂ} (hY : MemLp Y 2 torusHaar) (qs : List ThickProgression)
    {t d c : ℝ} (ht : 0 < t) (hd : 0 < d) (hs : MeasurableSet (Function.support Y))
    (hlow : ∀ x ∈ Function.support Y, d*t ≤ ‖Y x‖) (Q : ThickProgression)
    (h : c/t ≤ torusHaar.real (Q.carrier ∩ Function.support (remainder qs Y))) :
    (d^2*c)*t ≤ partEnergy Y (Q.carrier \ covered qs) := by
  let E := Q.carrier ∩ Function.support (remainder qs Y)
  have hE : MeasurableSet E := Q.compact_carrier.measurableSet.inter
    (by rw [support_remainder]; exact hs.diff (covered_measurable qs))
  have he (x : Torus) (hx : x ∈ E) := (show x ∈ Function.support Y \ covered qs from support_remainder qs Y ▸ hx.2)
  have hsub : E ⊆ Q.carrier \ covered qs := fun x hx => ⟨hx.1,(he x hx).2⟩
  have hi := hY.integrable_norm_pow (p := 2) (by decide)
  have h₁ := setIntegral_ge_of_const_le_real hE (measure_ne_top torusHaar E) (f := fun x => ‖Y x‖^2)
    (fun x hx => pow_le_pow_left₀ (mul_nonneg hd.le ht.le) (hlow x (he x hx).1) 2) hi.integrableOn
  have h₂ := (div_le_iff₀ ht).mp h
  change c ≤ torusHaar.real E*t at h₂
  apply le_trans _ (h₁.trans (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall hsub)))
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg d) ht.le)]

/-- All three conclusions of the energy extraction, for sequences satisfying
the size estimates of Lemma 3.3. The final fourth-moment bound uses ThickInverse. -/
theorem concentration_of_thickInverse (hinv : ThickInverse) (Y : ℕ → Torus → ℂ) (t : ℕ → ℝ)
    {M Λ U d ε cap : ℝ} (hΛ : 0 < Λ) (hU : 0 < U) (hd : 0 < d) (hε : 0 < ε) (hcap : 0 < cap)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop) (hY : ∀ n, MemLp (Y n) 2 torusHaar)
    (hM : ∀ n, (∫ x, ‖Y n x‖^2 ∂torusHaar) ≤ M*t n)
    (hs : ∀ n, MeasurableSet (Function.support (Y n)))
    (hsize : ∀ n, torusHaar.real (Function.support (Y n)) ≤ Λ/t n)
    (hu : ∀ n x, ‖Y n x‖ ≤ U*t n) (hlow : ∀ n, ∀ x ∈ Function.support (Y n), d*t n ≤ ‖Y n x‖) :
    ∃ (κ : ℝ) (σ : ℕ → ℕ) (k J : ℕ) (qs : ℕ → List ThickProgression),
      0 < κ ∧ κ ≤ cap ∧ StrictMono σ ∧ (k:ℝ) ≤ M/κ ∧
      (∀ n, (qs n).length = k ∧ EnergyPacking (Y (σ n)) (t (σ n)) κ J (qs n) ∧
        ∀ Q ∈ qs n, κ*t (σ n) ≤ (U*t (σ n))^2*torusHaar.real Q.carrier) ∧
      (∀ j : ℕ, ∀ᶠ n in atTop, ∀ Q : ThickProgression, Q.controlled j (t (σ n)) →
        partEnergy (Y (σ n)) (Q.carrier \ covered (qs n)) < κ*t (σ n)) ∧
      ∀ᶠ n in atTop, fourthMoment (remainder (qs n) (Y (σ n))) ≤ ε*t (σ n) := by
  obtain ⟨c,T,J₀,hc,hinv⟩ := hinv (ε/U^4) Λ (by positivity) hΛ
  let κ := min (d^2*c) cap
  have hκ : 0 < κ := lt_min (by positivity) hcap
  obtain ⟨σ,k,J,qs,hσ,hk,hpack,hmax⟩ := maximal_energy_packing Y t hκ ht hY hM
  refine ⟨κ,σ,k,J,qs,hκ,min_le_right _ _,hσ,hk,fun n => ⟨(hpack n).1,(hpack n).2,
    fun Q hQ => (hpack n).2.volume_bound (hY _) (hu _) Q hQ⟩,hmax,?_⟩
  filter_upwards [hmax J₀,(htop.comp hσ.tendsto_atTop).eventually_ge_atTop T] with n hn hT
  let i := σ n
  let f := remainder (qs n) (Y i)
  let E := Function.support f
  have hti := ht i
  have hE : MeasurableSet E := by change MeasurableSet (Function.support (remainder _ _)); rw [support_remainder]; exact (hs _).diff (covered_measurable _)
  have hsub : E ⊆ Function.support (Y i) := by change Function.support (remainder _ _) ⊆ _; rw [support_remainder]; exact diff_subset
  have hbound (x : Torus) : ‖f x‖ ≤ U*t i := by
    by_cases hx : x ∈ covered (qs n) <;> simp [f,remainder,hx,hu i x,mul_nonneg hU.le hti.le]
  have hfi := ((hY i).indicator (covered_measurable (qs n)).compl.nullMeasurableSet).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hfour := fourthMoment_le_energy (mul_nonneg hU.le hti.le) hE (Subset.rfl : Function.support f ⊆ E) hbound hfi
  by_contra! hbad
  have hlarge : ε*t i ≤ (U*t i)^4*additiveEnergy E := le_trans (le_of_lt hbad) hfour
  have hl : ε/U^4/(t i)^3 ≤ additiveEnergy E := by
    apply (div_le_iff₀ (pow_pos hti 3)).mpr
    apply (div_le_iff₀ (pow_pos hU 4)).mpr
    apply (mul_le_mul_iff_left₀ hti).mp
    convert hlarge using 1; ring
  obtain ⟨Q,hQ,hinter⟩ := hinv (t i) hT hti E hE ((measureReal_mono hsub).trans (hsize i)) hl
  exact (not_le_of_gt (hn Q hQ)) ((mul_le_mul_of_nonneg_right (min_le_left _ _) hti.le).trans
    (capture_cost (hY i) _ hti hd (hs i) (hlow i) Q hinter))

end Littlewood
