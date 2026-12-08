module

public import Littlewood.StableGeometry
public import Littlewood.GreenRuzsa

@[expose] public section

/-! The common function, subsequence, class sums, heavy set and remainder
used in Lemma 3.12, constructed from the local scale hypothesis. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood

/-- All the objects here are indexed by the same subsequence σ. In
particular the Fourier approximation and residual estimates concern the
very same Y whose disjoint pieces define heavy. -/
structure ReconstructionPartition (A : ℕ → Finset ℤ) (t : ℕ → ℝ) (B l cap : ℝ) where
  σ : ℕ → ℕ
  mono : StrictMono σ
  Y : ℕ → Torus → ℂ
  k : ℕ
  Q : ℕ → Fin k → ThickProgression
  c : Fin k → Fin k
  P : ℕ → Fin k → ThickProgression
  K : ℕ
  heavy : Finset (Fin k)
  κ : ℝ
  κ_pos : 0 < κ
  κ_le : κ ≤ cap
  count_le : (k:ℝ) ≤ 40*B*l^3*Real.log l/κ
  memLp : ∀ n, MemLp (Y n) 2 torusHaar
  pointwise : ∀ n x, ‖Y n x‖ ≤ l^3*t (σ n)
  energy : ∀ n, (∫ x, ‖Y n x‖^2 ∂torusHaar) ≤ 40*B*l^3*Real.log l*t (σ n)
  mass : ∀ n, (∫ x, ‖Y n x‖ ∂torusHaar) ≤ 40*B*Real.log l
  approximation : ∀ n H m, prefixEnergy (diffFrequencies (A (σ n)) H)
    (differences H (indicator (A (σ n)))) m ≤ 2*t (σ n) →
    halfLineError (Y n) (A (σ n)) H m ≤ (28*(2^H.length:ℝ)^2+72)*B*t (σ n)/l^2
  idempotent : ∀ i, c (c i) = c i
  contained : ∀ n i, (Q n i).carrier ⊆ (P n (c i)).carrier
  controlled : ∀ n i, (P n i).controlled K (t (σ n))
  separated : ∀ i j, c i ≠ c j → Tendsto (fun n => t (σ n)*
    torusHaar.real ((P n (c i)).carrier+(P n (c j)).carrier)) atTop atTop
  heavy_card : (heavy.card:ℝ) ≤ 2560*Real.pi*B
  heavy_iff : ∀ n i, i ∈ heavy ↔ (1/(64*Real.pi))*Real.log l ≤
    ∫ x, ‖classPiece (Q n) c (Y n) i x‖ ∂torusHaar
  residual : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ S : ThickProgression, S.controlled j (t (σ n)) →
    partEnergy (Y n) (S.carrier \ covered (List.ofFn (Q n))) < κ*t (σ n)
  fourth : ∀ᶠ n in atTop, fourthMoment (remainder (List.ofFn (Q n)) (Y n)) ≤ (1/l^8)*t (σ n)

private theorem packing_controlled {Y : Torus → ℂ} {t κ : ℝ} {J : ℕ} {qs : List ThickProgression}
    (h : EnergyPacking Y t κ J qs) : ∀ q ∈ qs, q.controlled J t := by
  induction qs with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2.2 q hq

/-- Lemmas 3.3–3.11 on one subsequence, for the exponential sums used
in the inverse theorem. The prime-cyclic Green–Ruzsa theorem is the
only external structural hypothesis. -/
theorem reconstruction_partition (gr : PrimeGreenRuzsa) (A : ℕ → Finset ℤ)
    (t : ℕ → ℝ) (ν : ℕ → ℕ) {B l cap : ℝ} (hl : 2 ≤ l) (hB : 0 < B) (hcap : 0 < cap)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hν : ∀ n, l^3 ≤ ν n) (hloc : ∀ n, LocalAverage (A n) B (t n) (ν n)) :
    Nonempty (ReconstructionPartition A t B l cap) := by
  classical
  obtain ⟨Y,κ,σ,k,J,qs,hY,hA,hκ,hcapκ,hσ,hk,hq,hr,hf⟩ :=
    extract_from_local_scales_with_bounds (thickInverse_of_greenRuzsa gr) A t ν hl hB hcap ht htop hν hloc
  let q (n : ℕ) (i : Fin k) : ThickProgression := (qs n).get (i.cast (hq n).1.symm)
  have get_mem (n i) : q n i ∈ qs n := List.get_mem _ _
  have restore (n : ℕ) : List.ofFn (q n) = qs n := by
    apply List.ext_get <;> simp [q,(hq n).1]
  have lower (n i) : κ/l^6 ≤ t (σ n) * torusHaar.real (q n i).carrier := by
    have h := (hq n).2.2 _ (get_mem n i)
    apply (div_le_iff₀ (by positivity : 0 < l^6)).mpr
    apply (le_of_mul_le_mul_right (a := t (σ n)) (b := κ) (c := t (σ n)*torusHaar.real (q n i).carrier*l^6) ?_ (ht _))
    calc
      κ * t (σ n) ≤ _ := h
      _ = _ := by ring
  obtain ⟨τ,c,P,K,hτ,hid,hinc,hctrl,hsep⟩ := simultaneous_class_geometry q (fun n => t (σ n))
    (a := κ/l^6) (by positivity) (fun n => ht _) (fun n i => packing_controlled (hq n).2.1 _ (get_mem n i)) lower
  obtain ⟨ρ,H,hρ,hcard,hheavy⟩ := heavy_classes_at_log_scale (fun n => q (τ n)) c
    (fun n => Y (σ (τ n))) (fun n => (hY _).1) (by linarith : 1 < l) (fun n => (hA _).1)
  let δ := τ ∘ ρ
  have hδ : StrictMono δ := hτ.comp hρ
  refine ⟨{ σ := σ ∘ δ, mono := hσ.comp hδ, Y := fun n => Y (σ (δ n)), k := k, Q := fun n => q (δ n),
            c := c, P := fun n => P (ρ n), K := K, heavy := H, κ := κ, κ_pos := hκ, κ_le := hcapκ,
            count_le := hk, memLp := fun n => (hY _).1, pointwise := fun n => (hY _).2.1,
            energy := fun n => (hY _).2.2, mass := fun n => (hA _).1, approximation := fun n => (hA _).2,
            idempotent := hid, contained := fun n => hinc _, controlled := fun n i => (hctrl _ i).1,
            separated := fun i j hij => (hsep _ _ hij).comp hρ.tendsto_atTop,
            heavy_card := hcard, heavy_iff := hheavy, residual := ?_, fourth := ?_ }⟩
  · intro j
    simpa only [Function.comp_apply,restore] using hδ.tendsto_atTop.eventually (hr j)
  · simpa only [Function.comp_apply,restore] using hδ.tendsto_atTop.eventually hf

end Littlewood
