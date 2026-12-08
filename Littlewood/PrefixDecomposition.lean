module

public import Littlewood.SignedClasses
public import Littlewood.CounterexampleWindow

@[expose] public section

/-! Fit the expanded signed light components and residual to the
integer template on the whole cutoff half-line of Lemma 3.13. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Littlewood

theorem multiplier_L2 (H : List ℤ) {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) :
    MemLp (fun x => multiplier H x*f x) 2 torusHaar := by
  apply hf.of_le_mul ((multiplier H).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) (c := (2:ℝ)^H.length)
  exact ae_of_all _ fun x => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (multiplier_bound H x) (norm_nonneg _))

theorem prefixSpectrum_add {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar) (m : ℤ) :
    prefixSpectrum (f+g) (hf.add hg) m = prefixSpectrum f hf m + prefixSpectrum g hg m := by
  ext j
  simp only [lp.coeFn_add,Pi.add_apply]
  change (if j ≤ m then fourierCoeff (f+g) j else 0) = (if j ≤ m then fourierCoeff f j else 0)+(if j ≤ m then fourierCoeff g j else 0)
  by_cases hj : j ≤ m
  · simp only [if_pos hj]; unfold fourierCoeff
    simp only [Pi.add_apply,smul_add]
    apply integral_add <;> apply Integrable.bdd_mul (c := 1) <;> first
      | exact hf.integrable (by norm_num)
      | exact hg.integrable (by norm_num)
      | exact (fourier (-j)).continuous.aestronglyMeasurable
      | exact ae_of_all _ fun x => (norm_character _ x).le
  · simp [hj]

theorem prefixSpectrum_sum {ι : Type*} (I : Finset ι) (f : ι → Torus → ℂ) (hf : ∀ i, MemLp (f i) 2 torusHaar) (m : ℤ) :
    prefixSpectrum (∑ i ∈ I, f i) (memLp_finsetSum' _ (fun i _ => hf i)) m = ∑ i ∈ I, prefixSpectrum (f i) (hf i) m := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext j
    change (if j ≤ m then fourierCoeff _ j else 0) = _
    simp [fourierCoeff]
  | insert i I hi ih =>
    simp only [sum_insert hi]
    rw [prefixSpectrum_add (hf i) (memLp_finsetSum' I (fun i _ => hf i)),ih]

theorem prefixSpectrum_energy {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (m : ℤ) :
    ‖prefixSpectrum f hf m‖^2 ≤ ∫ x, ‖f x‖^2 ∂torusHaar := by
  have eq : prefixSpectrum f hf m = cutVector (fourierVector f hf) m := by
    ext j; change (if j ≤ m then fourierCoeff f j else 0) = (if j ≤ m then fourierVector f hf j else 0)
    rw [fourierVector_apply]
  rw [eq]
  exact (cutVector_norm_le _ _).trans_eq (fourierVector_energy hf)

theorem prefix_error_eq {A : Finset ℤ} (Y : Torus → ℂ) (hY : MemLp Y 2 torusHaar) (H : List ℤ) (m : ℤ) (X : Finset ℤ)
    (hX : ∀ j, j ∈ X ↔ j ≤ m ∧ differences H (indicator A) j ≠ 0) :
    ‖prefixSpectrum (fun x => multiplier H x*Y x) (multiplier_L2 H hY) m -
      maskVector X (fun j => ((differences H (indicator A) j:ℤ):ℂ))‖^2 = halfLineError Y A H m := by
  let w := differences H (indicator A)
  rw [← (vector_energy _).tsum_eq]
  apply Eq.trans _ (tsum_subtype (Set.Iic m) (fun j => ‖fourierCoeff (fun x => multiplier H x*Y x) j - (w j:ℂ)‖^2)).symm
  apply tsum_congr
  intro j
  simp only [lp.coeFn_sub,Pi.sub_apply]
  change ‖(if j ≤ m then fourierCoeff (fun x => multiplier H x*Y x) j else 0) - maskVector X (fun j => (w j:ℂ)) j‖^2 = _
  rw [maskVector_apply]
  by_cases h : j ≤ m
  · rw [Set.indicator_of_mem (show j ∈ Set.Iic m from h),if_pos h]
    by_cases he : w j = 0
    · have hx : j ∉ X := fun hx => (hX j |>.mp hx).2 he
      simp [hx,he]
    · rw [if_pos ((hX j).mpr ⟨h,he⟩)]
  · have hx : j ∉ X := fun hx => h ((hX j).mp hx).1
    simp [h,hx,Set.indicator_of_notMem (show j ∉ Set.Iic m from h)]

namespace ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

/-- The global approximation after discarding the damped heavy pieces.
The loss from summing the heavy terms is their number, uniformly bounded
in terms of B. -/
theorem signed_prefix_fit {p : ℕ} (n : ℕ) (h : Fin p → ℤ) (m : ℤ) (X : Finset ℤ)
    (hX : ∀ j, j ∈ X ↔ j ≤ m ∧ differences (List.ofFn h) (indicator (A (D.σ n))) j ≠ 0)
    {R d : ℝ} (hfit : halfLineError (D.Y n) (A (D.σ n)) (List.ofFn h) m ≤ R)
    (hdamp : (∑ i, ∫ x, ‖multiplier (List.ofFn h) x*D.piece n (D.heavyIndex i) x‖^2 ∂torusHaar) ≤ d) :
    ‖(∑ a ∈ D.lightIndices p, prefixSpectrum (D.signedPiece n a h) (D.signed_L2 n a h) m) +
      prefixSpectrum (dampedRemainder (List.ofFn (D.Q n)) (D.Y n) (List.ofFn h)) (dampedRemainder_memLp (D.memLp n) _ _) m -
      maskVector X (fun j => ((differences (List.ofFn h) (indicator (A (D.σ n))) j:ℤ):ℂ))‖^2 ≤ 2*R+2*D.heavy.card*d := by
  let H := List.ofFn h
  let F (a : Fin D.k × Finset (Fin p)) := D.signedPiece n a h
  let G (i : Fin D.heavy.card) (x : Torus) := multiplier H x*D.piece n (D.heavyIndex i) x
  let res := dampedRemainder (List.ofFn (D.Q n)) (D.Y n) H
  let total (x : Torus) := multiplier H x * D.Y n x
  let mask := maskVector X (fun j => ((differences H (indicator (A (D.σ n))) j:ℤ):ℂ))
  have hG (i) : MemLp (G i) 2 torusHaar := multiplier_L2 H (D.piece_L2 n _)
  have hres : MemLp res 2 torusHaar := dampedRemainder_memLp (D.memLp n) _ _
  have htotal : MemLp total 2 torusHaar := multiplier_L2 H (D.memLp n)
  let V := ∑ a ∈ D.lightIndices p, prefixSpectrum (F a) (D.signed_L2 n a h) m
  let Z := prefixSpectrum res hres m
  let W := ∑ i, prefixSpectrum (G i) (hG i) m
  have decomp : V+Z+W = prefixSpectrum total htotal m := by
    have eq : (∑ a ∈ D.lightIndices p, F a)+res+(∑ i, G i) = total := by
      funext x
      simpa only [F,G,res,total,H,Pi.add_apply,Finset.sum_apply] using D.signed_expansion n h x
    dsimp only [V,Z,W]
    rw [← prefixSpectrum_sum,← prefixSpectrum_sum,← prefixSpectrum_add,← prefixSpectrum_add]
    congr 1
  have estimate : ‖W‖^2 ≤ D.heavy.card*d := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    have c := sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset (Fin D.heavy.card)) (fun _ => 1) (fun i => ‖prefixSpectrum (G i) (hG i) m‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at c
    exact c.trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => prefixSpectrum_energy (hG i) m).trans hdamp) (Nat.cast_nonneg _))
  have fit : ‖prefixSpectrum total htotal m-mask‖^2 ≤ R := (prefix_error_eq (D.Y n) (D.memLp n) H m X hX).le.trans hfit
  change ‖V+Z-mask‖^2 ≤ _
  rw [show V+Z-mask = (prefixSpectrum total htotal m-mask)-W by rw [← decomp]; abel]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (prefixSpectrum total htotal m-mask) W) 2,
    sq_nonneg (‖prefixSpectrum total htotal m-mask‖-‖W‖),fit,estimate]

end ReconstructionPartition
end Littlewood
