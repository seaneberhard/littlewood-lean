module

public import Littlewood.ShiftCorrelations
public import Littlewood.PrefixNet

@[expose] public section

/-! Lemma 3.12 for a non-heavy class after fixing all shifts except one.
Bounds hold for every second frequency vector and every integer cutoff. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Littlewood

def fourierVector (f : Torus → ℂ) (hf : MemLp f 2 torusHaar) : SpectralVector :=
  fourierBasis.repr (hf.toLp f)

theorem fourierVector_apply {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) (n : ℤ) :
    fourierVector f hf n = fourierCoeff f n := by
  rw [fourierVector,fourierBasis_repr,coeff_ae hf.coeFn_toLp]

theorem fourierVector_energy {f : Torus → ℂ} (hf : MemLp f 2 torusHaar) :
    ‖fourierVector f hf‖^2 = ∫ y, ‖f y‖^2 ∂torusHaar := by
  have h : HasSum (fun n => ‖fourierVector f hf n‖^2) (‖fourierVector f hf‖^2) := vector_energy _
  simp_rw [fourierVector_apply] at h
  exact h.tsum_eq.symm.trans (parseval_function hf)

theorem memLp_modulate {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (h : ℤ) :
    MemLp (fun y => fourier h y*φ y) 2 torusHaar :=
  hφ.of_le_mul ((fourier h).continuous.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (c := 1) (ae_of_all _ fun y => by simp only [norm_mul,norm_character,le_refl])

def shiftedVector (φ : Torus → ℂ) (hφ : MemLp φ 2 torusHaar) (h : ℤ) :=
  fourierVector (fun y => fourier h y*φ y) (memLp_modulate hφ h)

theorem shiftedVector_apply {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (h n : ℤ) :
    shiftedVector φ hφ h n = fourierCoeff φ (n-h) := (fourierVector_apply ..).trans (coeff_modulate φ h n)

theorem shiftedVector_energy {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (h : ℤ) :
    ‖shiftedVector φ hφ h‖^2 = ∫ y, ‖φ y‖^2 ∂torusHaar := by
  simpa only [shiftedVector,norm_mul,norm_character,one_mul] using fourierVector_energy (memLp_modulate hφ h)

theorem expected_vector_pairing {S V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V)
    (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (hs : Function.support φ ⊆ S)
    {L δ : ℝ} (hL : ∀ y, ‖φ y‖ ≤ L) (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ)
    (v : SpectralVector) :
    (∫ h, ‖⟪shiftedVector φ hφ h,v⟫_ℂ‖^2 ∂p.toMeasure) ≤ δ*L^2*‖v‖^2 := by
  let ψ := (fourierBasis (T := (1:ℝ))).repr.symm v
  have hvψ : v = fourierBasis.repr ψ := (fourierBasis.repr.apply_symm_apply v).symm
  have he (h : ℤ) : ⟪shiftedVector φ hφ h,v⟫_ℂ = ∫ y, ⟪fourier h y*φ y,ψ y⟫_ℂ ∂torusHaar := by
    change ⟪fourierBasis.repr ((memLp_modulate hφ h).toLp _),v⟫_ℂ = _
    rw [hvψ,LinearIsometryEquiv.inner_map_map,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_modulate hφ h).coeFn_toLp] with y hy
    exact congrArg (fun z => ⟪z,ψ y⟫_ℂ) hy
  have hψ : MemLp (⇑ψ) 2 torusHaar := Lp.memLp ψ
  have hvec : fourierVector (⇑ψ) hψ = v := by
    rw [fourierVector,Lp.toLp_coeFn,hvψ]
  have H := shift_pairing_bound hV hv p hp hφ.aestronglyMeasurable hψ hs hL hδ
  simp_rw [he]
  apply H.trans
  rw [← hvec,fourierVector_energy]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hψ.integrable_norm_pow (p := 2) (by decide))
    (ae_of_all _ fun _ => sq_nonneg _)) (mul_nonneg (measureReal_nonneg.trans (hδ 0)) (sq_nonneg L))

/-- Both same-class estimates, for the actual modulation by h. The second
vector v can already include every shift held fixed in this conditioning. -/
theorem same_class_random_correlations {S V : Set Torus} (hV : MeasurableSet V) (hv : 0 < torusHaar.real V)
    (p : PMF ℤ) (hp : ∀ n, (p n).toReal = waveWeight V n)
    {φ : Torus → ℂ} (hφ : MemLp φ 2 torusHaar) (hs : Function.support φ ⊆ S)
    {L δ η : ℝ} (hL : ∀ y, ‖φ y‖ ≤ L) (hδ : ∀ x, torusHaar.real (convFiber S V x) ≤ δ)
    (v : SpectralVector) (hη : 0 < η) :
    (∫ h, ∑' n, ‖shiftedVector φ hφ h n‖^2*‖v n‖^2 ∂p.toMeasure) ≤ δ*L^2*torusHaar.real S*‖v‖^2 ∧
    (∫ h, ⨆ m : ℤ, ‖⟪shiftedVector φ hφ h,cutVector v m⟫_ℂ‖^2 ∂p.toMeasure) ≤
      2*((⌊‖v‖^2/η⌋₊:ℝ)+1)*(δ*L^2*‖v‖^2)+2*(∫ y, ‖φ y‖^2 ∂torusHaar)*η := by
  have hnorm : HasSum (fun n => ‖v n‖^2) (‖v‖^2) := vector_energy _
  have hβ := mul_nonneg (measureReal_nonneg.trans (hδ 0)) (sq_nonneg L)
  constructor
  · simpa only [shiftedVector_apply,hnorm.tsum_eq] using
      expected_mixed_shift hV hv p hp hφ.aestronglyMeasurable hs hL hδ (fun n => sq_nonneg ‖v n‖) hnorm.summable
  · apply expected_prefix_sup p _ v (fun h => (shiftedVector_energy hφ h).le) (mul_nonneg hβ (sq_nonneg _)) hη
    intro m
    exact (expected_vector_pairing hV hv p hp hφ hs hL hδ _).trans
      (mul_le_mul_of_nonneg_left (cutVector_norm_le v m) hβ)

end Littlewood
