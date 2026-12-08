module

public import Littlewood.PrefixDecomposition

@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace
namespace Littlewood.ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

theorem signed_mixed_le {p : ℕ} (n : ℕ) (a b : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (X : Finset ℤ) :
    (∑ j ∈ X, (‖fourierCoeff (D.signedPiece n a h) j‖*‖fourierCoeff (D.signedPiece n b h) j‖)^2) ≤
      mixedMass (D.lightVector n a h) (D.lightVector n b h) := by
  simpa [D.signed_coeff,norm_mul] using finite_mixed_le (D.lightVector n a h) (D.lightVector n b h) X

theorem signed_cut {p : ℕ} (n) (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (m) :
    prefixSpectrum (D.signedPiece n a h) (D.signed_L2 n a h) m =
      ((-1:ℂ)^a.2.card) • cutVector (D.lightVector n a h) m := by
  ext j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change (if j ≤ m then fourierCoeff _ j else 0) = _*(if j ≤ m then _ else 0)
  split <;> simp [signed_coeff]

theorem signed_pair_le {p : ℕ} (n) (a b : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (m) :
    ‖⟪prefixSpectrum (D.signedPiece n a h) (D.signed_L2 n a h) m,
      prefixSpectrum (D.signedPiece n b h) (D.signed_L2 n b h) m⟫_ℂ‖^2 ≤ prefixPeak (D.lightVector n a h) (D.lightVector n b h) := by
  rw [D.signed_cut,D.signed_cut,inner_smul_left,inner_smul_right]
  simpa [norm_mul] using cutVector_pairing (D.lightVector n a h) (D.lightVector n b h) m

/-- All signed light pieces have the required prefix pairing with the
actual residual. This estimate is uniform over the cutoff and the tuple. -/
theorem signed_remainder_bound (p : ℕ) (hl : 1 < l) (hB : 0 < B)
    (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : Fin D.k × Finset (Fin p)) (h : Fin p → ℤ) (m : ℤ),
      ‖⟪prefixSpectrum (D.signedPiece n a h) (D.signed_L2 n a h) m,
        prefixSpectrum (dampedRemainder (List.ofFn (D.Q n)) (D.Y n) (List.ofFn h))
        (dampedRemainder_memLp (D.memLp n) _ _) m⟫_ℂ‖ ≤
      ((2:ℝ)^p*Real.sqrt ((40*B*l^3*Real.log l)*D.κ)+ε)*t (D.σ n) := by
  have hlp : 0 < l := by linarith
  have hlog := Real.log_pos hl
  have bound (i : Fin D.k) := remainder_prefix_bound (fun n => D.P n i) (fun n => List.ofFn (D.Q n)) D.Y (t ∘ D.σ)
    (p := p) (by positivity : 0 < 40*B*Real.log l) (by positivity : 0 < 40*B*l^3*Real.log l)
    (pow_pos hlp 3) D.κ_pos.le hε (fun n => ht _) (htop.comp D.mono.tendsto_atTop)
    (Eventually.of_forall fun n => D.controlled n i) D.memLp D.pointwise
    (fun n => by simpa [arcEnergy] using D.energy n) D.residual
  filter_upwards [eventually_all.mpr bound] with n hn a h m
  have hh := hn a.1 (D.signedPiece n a h) (D.signed_L2 n a h) (D.signed_support n a h)
    (fun x => (D.norm_signedPiece n a h x).le.trans ((D.piece_norm n a.1 x).trans (D.pointwise n x)))
    (by simpa [arcMass] using D.piece_mass n a.1) (by simpa [arcEnergy] using D.piece_energy n a.1)
    (List.ofFn h) (by simp) m
  apply le_trans _ hh
  apply le_of_eq; congr 1
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro j
  change ⟪if j ≤ m then _ else (0:ℂ),if j ≤ m then _ else (0:ℂ)⟫_ℂ = ⟪if j ≤ m then _ else (0:ℂ),fourierVector _ _ j⟫_ℂ
  split <;> simp [fourierVector_apply]

end Littlewood.ReconstructionPartition
