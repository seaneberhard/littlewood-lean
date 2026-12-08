module

public import Littlewood.RemainderWindow
public import Littlewood.Reconstruction

@[expose] public section

/-! The choice of scales, partition, shifts, first cutoff and finite
frequency set, in their order of dependence in Section 3. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Littlewood

/-- From the negation of the exact-sum case of Theorem 3.1, construct
counterexamples with all of the pre-winner estimates on a single tail.
The scale l is arbitrary after fixing B, and the residual cap is chosen
after l. The Green–Ruzsa input is explicit. -/
theorem counterexample_windows (gr : PrimeGreenRuzsa) (hfail : ¬ OneScaleReconstruction) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (l : ℝ), 2 ≤ l → ∀ cap : ℝ, 0 < cap →
    ∃ (A : ℕ → Finset ℤ) (t : ℕ → ℝ) (D : ReconstructionPartition A t B l cap)
      (h : ℕ → Fin D.heavy.card → ℤ) (e : ℕ → ℝ),
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ (m : ℤ) (X : Finset ℤ),
        let H := List.ofFn (h n)
        let s := t (D.σ n)
        let w := differences H (indicator (A (D.σ n)))
        (∀ j, j ∈ X ↔ j ≤ m ∧ w j ≠ 0) ∧
        (∀ j < m, prefixEnergy (diffFrequencies (A (D.σ n)) H) w j ≤ s) ∧
        s < ∑ j ∈ X, (w j:ℝ)^2 ∧ (∑ j ∈ X, (w j:ℝ)^2) ≤ 2*s ∧ (X.card:ℝ) ≤ 2*s ∧
        halfLineError (D.Y n) (A (D.σ n)) H m ≤ (28*((2:ℝ)^D.heavy.card)^2+72)*B*s/l^2 ∧
        dampedEnergy (fun i => D.piece n (D.heavyIndex i)) (h n) ≤ s/l^2 ∧
        (∑ j ∈ X, ‖fourierCoeff (dampedRemainder (List.ofFn (D.Q n)) (D.Y n) H) j‖^2) ≤
          2*(4:ℝ)^D.heavy.card*s/l^4 ∧
        ∀ a ∈ D.lightIndices D.heavy.card, ∀ b ∈ D.lightIndices D.heavy.card, a ≠ b →
          mixedMass (D.lightVector n a (h n)) (D.lightVector n b (h n)) ≤ e n*s ∧
          prefixPeak (D.lightVector n a (h n)) (D.lightVector n b (h n)) ≤ e n*s^2 := by
  obtain ⟨B,A,t,hB,hseq,htop,hbad⟩ := counterexamples_of_not_reconstruction hfail
  refine ⟨B,hB,?_⟩
  intro l hl cap hc
  let d (n : ℕ) := n + ⌈l^3⌉₊
  have hd : Tendsto d atTop atTop := tendsto_add_atTop_nat _
  have ht (n) : 0 < t (d n) := (by positivity : (0:ℝ) < ((d n+2:ℕ):ℝ)).trans_le (hseq _).2.1
  have hν (n) : l^3 ≤ ((d n+2:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈l^3⌉₊ ≤ d n+2 by dsimp [d]; omega))
  obtain ⟨D⟩ := reconstruction_partition gr (A ∘ d) (t ∘ d) (fun n => d n+2) hl (by linarith) hc
    ht (htop.comp hd) hν (fun n => (hseq _).2.2.1)
  obtain ⟨h,e,he,hh⟩ := D.vanishing_light_shifts (by linarith) (by linarith) ht (htop.comp hd)
    (fun C => hd.eventually (hbad C))
  refine ⟨A ∘ d,t ∘ d,D,h,e,ht,htop.comp hd,he,?_⟩
  have htD := ((htop.comp hd).comp D.mono.tendsto_atTop).eventually_ge_atTop ((4:ℝ)^D.heavy.card)
  filter_upwards [hh,htD,D.remainder_on_window (by linarith) ht] with n hn hscale hrem
  let H := List.ofFn (h n)
  have hlen : H.length = D.heavy.card := List.length_ofFn
  obtain ⟨m,X,hX,hprev,hlo,hhi,heq,hcard⟩ := first_difference_cutoff ((A ∘ d) (D.σ n)) H
    (by simpa only [hlen,Function.comp_apply] using hscale) hn.1
  exact ⟨m,X,hX,hprev,heq.symm ▸ hlo,heq.symm ▸ hhi,hcard,
    by simpa only [hlen] using D.approximation n H m hhi,hn.2.1,
    by simpa only [hlen] using hrem H X hcard,hn.2.2⟩

end Littlewood
