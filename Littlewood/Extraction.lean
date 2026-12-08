module

public import Littlewood.Concentration

@[expose] public section

/-! Disjoint pieces in Lemma 3.7 and their application to the same functions
which approximate every admissible half-line in Lemma 3.5. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace Littlewood

def layers : List ThickProgression → List (Set Torus)
  | [] => []
  | q::qs => (q.carrier \ covered qs)::layers qs

theorem layer_subset {qs : List ThickProgression} {S : Set Torus} (h : S ∈ layers qs) : S ⊆ covered qs := by
  induction qs with
  | nil => simp [layers] at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact diff_subset.trans subset_union_left
    · exact (ih h).trans subset_union_right

theorem layers_disjoint (qs : List ThickProgression) : (layers qs).Pairwise Disjoint := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih => exact .cons (fun S h => Set.disjoint_left.mpr fun x hx hy => hx.2 (layer_subset h hy)) ih

theorem energy_decomposition (qs : List ThickProgression) (Y : Torus → ℂ) (x : Torus) :
    Y x = remainder qs Y x + ((layers qs).map (fun S => S.indicator Y x)).sum := by
  induction qs with
  | nil => simp [remainder,covered,layers]
  | cons q qs ih =>
    rw [ih, layers,List.map_cons,List.sum_cons]
    by_cases hq : x ∈ q.carrier <;> by_cases hs : x ∈ covered qs <;>
      simp [remainder,covered,hq,hs]

/-- Exact-sum versions of Lemmas 3.3–3.7 for any sequence with good local
scales. The only structural hypothesis here is Proposition 2.10. -/
theorem extract_from_local_scales_with_bounds (hinv : ThickInverse) (A : ℕ → Finset ℤ)
    (t : ℕ → ℝ) (ν : ℕ → ℕ) {B l cap : ℝ} (hl : 2 ≤ l) (hB : 0 < B) (hcap : 0 < cap)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hν : ∀ n, l^3 ≤ ν n) (hloc : ∀ n, LocalAverage (A n) B (t n) (ν n)) :
    ∃ (Y : ℕ → Torus → ℂ) (κ : ℝ) (σ : ℕ → ℕ) (k J : ℕ) (qs : ℕ → List ThickProgression),
      (∀ n, MemLp (Y n) 2 torusHaar ∧ (∀ x, ‖Y n x‖ ≤ l^3*t n) ∧
        (∫ x, ‖Y n x‖^2 ∂torusHaar) ≤ 40*B*l^3*log l*t n) ∧
      (∀ n, (∫ x, ‖Y n x‖ ∂torusHaar) ≤ 40*B*log l ∧ ∀ (H : List ℤ) (m : ℤ),
        prefixEnergy (diffFrequencies (A n) H) (differences H (indicator (A n))) m ≤ 2*t n →
          halfLineError (Y n) (A n) H m ≤ (28*(2^H.length:ℝ)^2+72)*B*t n/l^2) ∧
      0 < κ ∧ κ ≤ cap ∧ StrictMono σ ∧ (k:ℝ) ≤ (40*B*l^3*log l)/κ ∧
      (∀ n, (qs n).length = k ∧ EnergyPacking (Y (σ n)) (t (σ n)) κ J (qs n) ∧
        ∀ Q ∈ qs n, κ*t (σ n) ≤ (l^3*t (σ n))^2*torusHaar.real Q.carrier) ∧
      (∀ j : ℕ, ∀ᶠ n in atTop, ∀ Q : ThickProgression, Q.controlled j (t (σ n)) →
        partEnergy (Y (σ n)) (Q.carrier \ covered (qs n)) < κ*t (σ n)) ∧
      ∀ᶠ n in atTop, fourthMoment (remainder (qs n) (Y (σ n))) ≤ (1/l^8)*t (σ n) := by
  choose c r u _ _ _ _ _ hYL hsupp hsize hamp hL hE herr using
    fun n => local_approximation_exists (A n) hl (ht n) hB (hν n) (hloc n)
  let Y (n : ℕ) := truncatedSum (A n) (u n) (c n)
  have hl₀ : 0 < l := by linarith
  have hu (n x) : ‖Y n x‖ ≤ l^3*t n := by
    by_cases hx : x ∈ Function.support (Y n)
    · simpa only [mul_comm] using (hamp n x hx).2
    · rw [not_ne_iff.mp hx,norm_zero]; exact mul_nonneg (pow_nonneg hl₀.le _) (ht n).le
  have hd (n) (x) (hx : x ∈ Function.support (Y n)) : (1/(2*l^3))*t n ≤ ‖Y n x‖ := by
    convert (hamp n x hx).1 using 1; ring
  have hm (n) : MeasurableSet (Function.support (Y n)) := (hsupp n) ▸ levelSet_measurable _ _
  obtain ⟨κ,σ,k,J,qs,h⟩ := concentration_of_thickInverse hinv Y t (Λ := 14*B*l^3)
    (M := 40*B*l^3*log l) (by positivity) (pow_pos hl₀ _) (by positivity : 0 < 1/(2*l^3))
    (by positivity : 0 < 1/l^8) hcap ht htop hYL hE hm hsize hu hd
  exact ⟨Y,κ,σ,k,J,qs,fun n => ⟨hYL n,hu n,hE n⟩,fun n => ⟨hL n,herr n⟩,h⟩

theorem extract_from_local_scales (hinv : ThickInverse) (A : ℕ → Finset ℤ)
    (t : ℕ → ℝ) (ν : ℕ → ℕ) {B l cap : ℝ} (hl : 2 ≤ l) (hB : 0 < B) (hcap : 0 < cap)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hν : ∀ n, l^3 ≤ ν n) (hloc : ∀ n, LocalAverage (A n) B (t n) (ν n)) :
    ∃ (Y : ℕ → Torus → ℂ) (κ : ℝ) (σ : ℕ → ℕ) (k J : ℕ) (qs : ℕ → List ThickProgression),
      (∀ n, (∫ x, ‖Y n x‖ ∂torusHaar) ≤ 40*B*log l ∧ ∀ (H : List ℤ) (m : ℤ),
        prefixEnergy (diffFrequencies (A n) H) (differences H (indicator (A n))) m ≤ 2*t n →
          halfLineError (Y n) (A n) H m ≤ (28*(2^H.length:ℝ)^2+72)*B*t n/l^2) ∧
      0 < κ ∧ κ ≤ cap ∧ StrictMono σ ∧ (k:ℝ) ≤ (40*B*l^3*log l)/κ ∧
      (∀ n, (qs n).length = k ∧ EnergyPacking (Y (σ n)) (t (σ n)) κ J (qs n) ∧
        ∀ Q ∈ qs n, κ*t (σ n) ≤ (l^3*t (σ n))^2*torusHaar.real Q.carrier) ∧
      (∀ j : ℕ, ∀ᶠ n in atTop, ∀ Q : ThickProgression, Q.controlled j (t (σ n)) →
        partEnergy (Y (σ n)) (Q.carrier \ covered (qs n)) < κ*t (σ n)) ∧
      ∀ᶠ n in atTop, fourthMoment (remainder (qs n) (Y (σ n))) ≤ (1/l^8)*t (σ n) := by
  obtain ⟨Y,κ,σ,k,J,qs,_,h⟩ := extract_from_local_scales_with_bounds hinv A t ν hl hB hcap ht htop hν hloc
  exact ⟨Y,κ,σ,k,J,qs,h⟩

end Littlewood
