module

public import Littlewood.ReconstructionPartition
public import Littlewood.CounterexampleShifts
public import Littlewood.RemainderLocalization
public import Littlewood.SimultaneousShifts

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise InnerProductSpace
namespace Littlewood.ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

abbrev piece (n : ℕ) (i : Fin D.k) := classPiece (D.Q n) D.c (D.Y n) i
theorem piece_L2 (n i) : MemLp (D.piece n i) 2 torusHaar := classPiece_memLp _ _ _ (D.memLp n) _

theorem piece_support (n i) : Function.support (D.piece n i) ⊆ (D.P n i).carrier := by
  apply Set.Subset.trans (Set.support_indicator_subset ..)
  exact classPatch_subset (fun j hj => hj ▸ D.contained n j)

theorem piece_norm (n i x) : ‖D.piece n i x‖ ≤ ‖D.Y n x‖ := by
  by_cases h : x ∈ classPatch (D.Q n) D.c i <;> simp [piece,classPiece,h]

theorem piece_mass (n i) : (∫ x, ‖D.piece n i x‖ ∂torusHaar) ≤ 40*B*Real.log l :=
  (integral_mono ((D.piece_L2 n i).integrable (by norm_num)).norm
    ((D.memLp n).integrable (by norm_num)).norm (D.piece_norm n i)).trans (D.mass n)

theorem piece_energy (n i) : (∫ x, ‖D.piece n i x‖^2 ∂torusHaar) ≤ 40*B*l^3*Real.log l*t (D.σ n) :=
  (integral_mono ((D.piece_L2 n i).integrable_norm_pow (p := 2) (by decide))
    ((D.memLp n).integrable_norm_pow (p := 2) (by decide))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (D.piece_norm n i x) 2)).trans (D.energy n)

theorem heavy_fixed {i : Fin D.k} (hl : 1 < l) (hi : i ∈ D.heavy) : D.c i = i := by
  by_contra h
  have empty : classPatch (D.Q 0) D.c i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp hx
    exact h (hj ▸ D.idempotent j)
  have hm := (D.heavy_iff 0 i).mp hi
  simp only [classPiece,empty,Set.indicator_empty,Pi.zero_apply,norm_zero,integral_zero] at hm
  exact (not_lt_of_ge hm) (mul_pos (by positivity) (Real.log_pos hl))

/-- Enumerate just the heavy labels. This also covers the empty heavy set. -/
def heavyIndex (i : Fin D.heavy.card) : Fin D.k := D.heavy.orderEmbOfFin rfl i

theorem heavyIndex_mem (i : Fin D.heavy.card) : D.heavyIndex i ∈ D.heavy := by
  exact D.heavy.orderEmbOfFin_mem rfl i

theorem heavy_energy (n : ℕ) :
    (∑ i, ∫ x, ‖D.piece n (D.heavyIndex i) x‖^2 ∂torusHaar) ≤ 40*B*l^3*Real.log l*t (D.σ n) := by
  apply le_trans _ ((classPiece_energy_le (D.Q n) D.c (D.Y n) (D.memLp n)).trans (D.energy n))
  let e := (D.heavy.orderEmbOfFin rfl).toEmbedding
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.map e) (t := Finset.univ)
    (f := fun i => ∫ x, ‖D.piece n i x‖^2 ∂torusHaar) (Finset.subset_univ _)
    (fun i _ _ => integral_nonneg (fun _ => sq_nonneg _))
  simpa only [Finset.sum_map,e,heavyIndex,piece,RelEmbedding.coe_toEmbedding] using h

/-- The heavy damping bound and retention of integer energy for the
actual heavy components and the same product law. -/
theorem heavy_laws (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ U : ProgressionSum, U.length ≤ C → (C:ℝ)*t n < errorEnergy (A n) U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (m : ℕ → Fin D.heavy.card → ℕ) (p : ℕ → Fin D.heavy.card → PMF ℤ),
      (∀ n i, 0 < m n i ∧ 2*m n i ≤ j) ∧
      (∀ n i h, (p n i h).toReal = waveWeight (m n i • (D.P n (D.heavyIndex i)).carrier) h) ∧
      (∀ n i y, y ∈ (D.P n (D.heavyIndex i)).carrier → 1-ε ≤ (shiftTransform (p n i) y).re) ∧
      (∀ᶠ n in atTop, (shiftProductLaw (p n)).real {h | diffEnergy (A (D.σ n)) (List.ofFn h) ≤ t (D.σ n)} < 1/4) ∧
      ∀ n, (∫ h, dampedEnergy (fun i => D.piece n (D.heavyIndex i)) h ∂shiftProductLaw (p n)) ≤
        (4^(D.heavy.card-1)*(2*ε))*(40*B*l^3*Real.log l*t (D.σ n)) := by
  obtain ⟨j,m,p,hm,hp,ha,hw⟩ := counterexample_shift_laws (A ∘ D.σ) (t ∘ D.σ)
    (htop.comp D.mono.tendsto_atTop) (fun n => ht _) (fun C => D.mono.tendsto_atTop.eventually (hbad C))
    (fun n i => D.P n (D.heavyIndex i)) (fun n i => D.controlled _ _) hε
  refine ⟨j,m,p,hm,hp,ha,hw,fun n => ?_⟩
  exact (expected_heavy_damping (p n) (fun i => D.piece n (D.heavyIndex i)) _
    (fun i => D.piece_L2 _ _) (fun i => D.piece_support _ _) (ha n)).trans
      (mul_le_mul_of_nonneg_left (D.heavy_energy n) (by positivity))

/-- Distinct classes have small mixed mass and small prefix peak,
uniformly in both Fourier modulations, even for modulations depending on n. -/
theorem distinct_modulations {i j : Fin D.k} (hi : D.c i = i) (hj : D.c j = j) (hne : i ≠ j)
    (hl : 1 < l) (hB : 0 < B) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ s z : ℤ,
      mixedMass (shiftedVector (D.piece n i) (D.piece_L2 n i) s) (shiftedVector (D.piece n j) (D.piece_L2 n j) z) ≤ e*t (D.σ n) ∧
      prefixPeak (shiftedVector (D.piece n i) (D.piece_L2 n i) s) (shiftedVector (D.piece n j) (D.piece_L2 n j) z) ≤ e*(t (D.σ n))^2 := by
  have sep := D.separated i j (by simpa [hi,hj] using hne)
  rw [hi,hj] at sep
  have ctl := fun n => And.intro (D.controlled n i) (D.controlled n j)
  have hlp : 0 < l := by linarith
  have hlog := Real.log_pos hl
  let E := 40*B*l^3*Real.log l
  have hE : 0 < E := by dsimp [E]; positivity
  have key₁ := different_class_mixed_decay _ _ _ (fun n => ht (D.σ n)) ctl sep hE he
  have key₂ := different_class_prefix_decay _ _ _ (fun n => ht (D.σ n)) (htop.comp D.mono.tendsto_atTop) ctl sep
    (by positivity : 0 < 40*B*Real.log l) hE (pow_pos hlp 3) (Real.sqrt_pos.mpr he)
  filter_upwards [key₁,key₂] with n hm hp
  let f (i : Fin D.k) (s : ℤ) (y : Torus) := fourier s y * D.piece n i y
  have hf (i s) : MemLp (f i s) 2 torusHaar := memLp_modulate (D.piece_L2 n i) s
  have normf (i s y) : ‖f i s y‖ = ‖D.piece n i y‖ := by simp [f,norm_character]
  have supp (i s) : Function.support (f i s) ⊆ (D.P n i).carrier :=
    fun y hy => D.piece_support n i (fun h => hy (by simp [f,h]))
  have energy (i s) : (∫ y, ‖f i s y‖^2 ∂torusHaar) ≤ E*t (D.σ n) := by simpa only [normf] using D.piece_energy n i
  have hsup (i s y) : ‖f i s y‖ ≤ l^3*t (D.σ n) := (normf i s y).le.trans ((D.piece_norm n i y).trans (D.pointwise n y))
  intro s z
  constructor
  · simpa only [shiftedVector,mixedMass,fourierVector_apply] using hm (f i s) (f j z) (hf i s) (hf j z) (supp i s) (supp j z) (energy i s) (energy j z)
  · rw [prefixPeak_comm, prefixPeak]
    apply ciSup_le
    intro m
    have hh := hp (f i s) (f j z) (hf i s) (hf j z) (supp i s) (supp j z) (hsup i s) (hsup j z)
      (by simpa [arcMass,normf] using D.piece_mass n i) (by simpa [arcEnergy] using energy i s) (by simpa [arcEnergy] using energy j z) m
    rw [norm_inner_symm]
    have eq : cutVector (shiftedVector (D.piece n i) (D.piece_L2 n i) s) m = prefixSpectrum (f i s) (hf i s) m := by
      ext a
      change (if a ≤ m then shiftedVector (D.piece n i) (D.piece_L2 n i) s a else 0) = (if a ≤ m then fourierCoeff (f i s) a else 0)
      simp only [shiftedVector,fourierVector_apply,f]
    rw [eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [mul_pow,Real.sq_sqrt he.le])

end Littlewood.ReconstructionPartition
