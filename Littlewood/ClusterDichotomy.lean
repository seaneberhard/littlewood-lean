module

public import Littlewood.EndpointStability
public import Littlewood.PeriodicRigidity

@[expose] public section

/-! Dichotomy for the nonzero grouped jumps in (2.6). Apart from the
explicit scale separation error, the mean has a uniform improvement,
unless the grouped primitive is a single signed or alternating progression. -/
noncomputable section
open Real MeasureTheory Finset
namespace Littlewood

def residueDFT {N : ℕ} [NeZero N] (v : ZMod N → ℤ) (j : ZMod N) : ℂ :=
  ZMod.dft (fun b => (v b:ℂ)) j

def groupedPrimitive {N : ℕ} (R : Finset ℤ) (v : ℤ → ZMod N → ℤ) (x : ℤ) :=
  ∑ i ∈ R,if i ≤ x/(N:ℤ) then v i (x:ZMod N) else 0

def groupedScaleMean {N : ℕ} [NeZero N] (R : Finset ℤ) (v : ℤ → ZMod N → ℤ)
    (f : ℤ → ℝ) (Γ : ℝ) :=
  (N:ℝ)⁻¹ * ∑ j : ZMod N, ((∫ s in (1:ℝ)..2,
      ‖waveSum R (fun i => residueDFT (v i) j) f s‖/s)/log 2+
    ((4+log 2)/log 2)*(∑ i ∈ R,‖residueDFT (v i) j‖)/sqrt Γ)

private theorem opposite_envelope (a : ℂ) (M : ℝ) :
    ‖a‖*(4/π) ≤ ∫ x,endpointEnvelope a (-a) M x ∂torusHaar := by
  let d (x : Torus) := ‖1-fourier (-1) x‖
  have hd : Continuous d := (continuous_const.sub (fourier (T := (1:ℝ)) (-1)).continuous).norm
  have eq (x : Torus) : ‖a+-a*fourier 1 x‖=‖a‖*d x := by
    rw [show a+-a*fourier 1 x=a*(1-fourier 1 x) by ring,norm_mul]
    dsimp only [d]; rw [fourier_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
  have h := integral_mono ((continuous_const.mul hd).integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _))
    ((endpointEnvelope_continuous a (-a) M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (eq x).symm.le.trans (le_max_left _ M))
  change (∫ x,‖a‖*d x ∂torusHaar) ≤ _ at h
  simpa only [integral_const_mul,d,mean_unit_chord] using h

/-- The same positive margin works for all moduli, all numbers of rows,
and all separated frequencies. -/
theorem grouped_scale_dichotomy :
    ∃ δ : ℝ, 0<δ ∧ ∀ (N : ℕ) [NeZero N] (R : Finset ℤ) (v : ℤ → ZMod N → ℤ)
      (f : ℤ → ℝ) (Γ : ℝ) (l r : ℤ), l ∈ R → r ∈ R → l<r →
      (∀ i ∈ R,v i ≠ 0) → (∑ i ∈ R,v i)=0 → 1 ≤ Γ →
      (∀ i ∈ R,f l ≤ f i ∧ f i ≤ f r) →
      (∀ i ∈ R,∀ k ∈ R,i ≠ k → Γ ≤ |f i-f k|) →
      4/π ≤ groupedScaleMean R v f Γ ∧
      (4/π+δ ≤ groupedScaleMean R v f Γ ∨
        ∃ (p : AP) (ε u : ℤ), |ε|=1 ∧ |u|=1 ∧ ∀ x,groupedPrimitive R v x=p.modulated ε u x) := by
  classical
  obtain ⟨η,hη,three⟩ := cyclic_three_endpoint_gap
  let δ := min η ((1/2)/π)
  have hδ : 0<δ := lt_min hη (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro N inst R v f Γ l r hl hr hlt hn hsum hΓ hrng hsep
  let z (j : ZMod N) (i : ℤ) := residueDFT (v i) j
  let M (j : ZMod N) := R.sup' ⟨l,hl⟩ (fun i => if i=l ∨ i=r then 0 else ‖z j i‖)
  let A (j : ZMod N) := ∫ x,endpointEnvelope (z j l) (z j r) (M j) x ∂torusHaar
  let B := (N:ℝ)⁻¹ * ∑ j,A j
  have n₀ : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have avg : B ≤ groupedScaleMean R v f Γ := by
    apply mul_le_mul_of_nonneg_left _ n₀
    apply sum_le_sum; intro j _
    have h := separated_frequency_average R (z j) f hl hr hlt.ne hΓ hrng hsep
    dsimp only at h
    change (∫ x,endpointEnvelope (z j l) (z j r) (M j) x ∂torusHaar)-_ ≤ _ at h
    exact (sub_le_iff_le_add).mp h
  by_cases hasInterior : ∃ i ∈ R,i ≠ l ∧ i ≠ r
  · obtain ⟨i,hi,hil,hir⟩ := hasInterior
    have big := three N (v l) (v r) (v i) (hn l hl) (hn r hr) (hn i hi)
    have mono (j : ZMod N) : (∫ x,endpointEnvelope (z j l) (z j r) ‖z j i‖ x ∂torusHaar) ≤ A j := by
      have hs : ‖z j i‖ ≤ M j := by
        have h := Finset.le_sup' (fun k => if k=l ∨ k=r then 0 else ‖z j k‖) hi
        simpa only [if_neg (not_or.mpr ⟨hil,hir⟩)] using h
      exact integral_mono ((endpointEnvelope_continuous ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((endpointEnvelope_continuous ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun _ => max_le_max_left _ hs)
    have h := big.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => mono j)) n₀).trans avg)
    exact ⟨(le_add_of_nonneg_right hη.le).trans h,Or.inl ((add_le_add_right (min_le_left ..) _).trans h)⟩
  have R₂ : R={l,r} := by
    ext i; constructor
    · intro hi; rcases eq_or_ne i l with eq|ne
      · simp [eq]
      · have e : i=r := by_contra (fun no => hasInterior ⟨i,hi,ne,no⟩)
        simp [e]
    · intro hi; rcases mem_insert.mp hi with e|h; exact e ▸ hl; exact (mem_singleton.mp h) ▸ hr
  rw [R₂,sum_insert (by simpa using hlt.ne : l ∉ ({r}:Finset ℤ)),sum_singleton] at hsum
  have op : v r=-(v l) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hsum)
  have zop (j : ZMod N) : z j r= -z j l := by
    dsimp only [z,residueDFT]; rw [op]
    rw [show (fun n => ((((-v l) n):ℤ):ℂ))= -(fun n => ((v l n:ℤ):ℂ)) by ext; simp,map_neg]; rfl
  have opp := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ =>
      (opposite_envelope (z j l) (M j)).trans_eq (by rw [← zop j] : _ = A j))) n₀
  rw [← sum_mul,← mul_assoc] at opp
  change ((N:ℝ)⁻¹*∑ j,‖residueDFT (v l) j‖)*(4/π) ≤ B at opp
  simp only [residueDFT] at opp; rw [← cyclicNorm_eq] at opp
  have factor := opp.trans avg
  have cpos : 0 ≤ 4/π := by positivity
  refine ⟨(one_mul (4/π) ▸ mul_le_mul_of_nonneg_right (one_le_cyclicNorm (v l) (hn _ hl)) cpos).trans factor,?_⟩
  by_cases high : 9/8 ≤ cyclicNorm (v l)
  · apply Or.inl; apply le_trans _ ((mul_le_mul_of_nonneg_right high cpos).trans factor)
    exact (add_le_add_right (min_le_right ..) _).trans_eq (by ring)
  obtain ⟨p,ε,u,hε,hu,fit⟩ := rigid_residue_interval (v l) (hn _ hl) (lt_of_not_ge high) (l*N) (r*N)
  refine Or.inr ⟨p,ε,u,hε,hu,fun x => ?_⟩
  rw [← fit,groupedPrimitive,R₂,sum_insert (by simpa using hlt.ne : l ∉ ({r}:Finset ℤ)),sum_singleton,op,Pi.neg_apply]
  have np : (0:ℤ)<N := by exact_mod_cast NeZero.pos N
  simp only [Int.le_ediv_iff_mul_le np]
  by_cases e₁ : l*N ≤ x <;> by_cases e₂ : r*N ≤ x
  · simp [e₁,e₂,not_lt.mpr e₂]
  · simp [e₁,e₂,lt_of_not_ge e₂]
  · exact False.elim (e₁ ((mul_le_mul_of_nonneg_right hlt.le np.le).trans e₂))
  · simp [e₁,e₂]

end Littlewood
