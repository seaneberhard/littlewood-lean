module

public import Littlewood.StoppingArcs
public import Littlewood.ProjectionDuality

@[expose] public section

/-! Local integral bounds at the leaves of the stopping-time decomposition. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Pointwise
namespace Littlewood

def arcMass (f : Torus → ℂ) (I : Set Torus) := ∫ x in I, ‖f x‖ ∂torusHaar
def arcEnergy (f : Torus → ℂ) (I : Set Torus) := ∫ x in I, ‖f x‖^2 ∂torusHaar
def arcPair (f u : Torus → ℂ) (I : Set Torus) := ∫ x in I, ⟪f x,u x⟫_ℂ ∂torusHaar

theorem pair_integrable {f u : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hu : MemLp u 2 torusHaar) :
    Integrable (fun x => ⟪f x,u x⟫_ℂ) torusHaar := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hu.toLp u)).congr
  filter_upwards [hf.coeFn_toLp,hu.coeFn_toLp] with x hx hy
  exact congrArg₂ (inner (𝕜 := ℂ)) hx hy

theorem arcMass_le {f : Torus → ℂ} {Q I : Set Torus} (hQ : MeasurableSet Q)
    (hf : Integrable f torusHaar) (hs : Function.support f ⊆ Q) {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) :
    arcMass f I ≤ L*torusHaar.real (Q ∩ I) := by
  have h (x : Torus) : ‖f x‖ ≤ Q.indicator (fun _ => L) x := by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]; exact hL x
    · rw [indicator_of_notMem hx,show f x = 0 from not_ne_iff.mp (fun h => hx (hs h)),norm_zero]
  apply (integral_mono hf.norm.integrableOn ((integrable_const L).indicator hQ).integrableOn h).trans_eq
  rw [setIntegral_indicator hQ,setIntegral_const]; simp [inter_comm,mul_comm]

theorem arcEnergy_le {f : Torus → ℂ} {Q I : Set Torus} (hQ : MeasurableSet Q)
    (hf : MemLp f 2 torusHaar) (hs : Function.support f ⊆ Q) {L : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) :
    arcEnergy f I ≤ L^2*torusHaar.real (Q ∩ I) := by
  have h (x : Torus) : ‖f x‖^2 ≤ Q.indicator (fun _ => L^2) x := by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
    · rw [indicator_of_notMem hx,show f x = 0 from not_ne_iff.mp (fun h => hx (hs h)),norm_zero]; norm_num
  apply (integral_mono (hf.integrable_norm_pow (p := 2) (by decide)).integrableOn ((integrable_const _).indicator hQ).integrableOn h).trans_eq
  rw [setIntegral_indicator hQ,setIntegral_const]; simp [inter_comm,mul_comm]

/-- Replace the function on a dense cell by its mean. The error has zero
integral and its mass is at most twice the original mass. -/
theorem dense_leaf_pairing {I : Set Torus} (hI : MeasurableSet I) (hv : 0 < torusHaar.real I)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    {ε L M d Γ : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (hΓ : 2 ≤ Γ)
    (hmass : arcMass f I ≤ 2*ε*L*torusHaar.real I) {c : Torus}
    (hs : I ⊆ Metric.closedBall c d) (hgfar : Function.support g ⊆ {x | Γ*d ≤ dist x c})
    (hbound : ∀ x, ‖g x‖ ≤ M) :
    ‖arcPair f (lowerProjection g hg 0) I‖ ≤
      Real.sqrt (2*ε*L*arcMass f I)*Real.sqrt (arcEnergy (lowerProjection g hg 0) I) +
      (16*Real.pi/Γ*M)*arcMass f I := by
  let v := torusHaar.real I
  let z := (∫ y in I, f y ∂torusHaar)/(v:ℂ)
  let B := I.indicator (fun y => f y-z)
  let u := lowerProjection g hg 0
  have hu := Lp.memLp u
  have hi := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hz : v*‖z‖ ≤ arcMass f I := by
    dsimp only [z]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv,mul_div_cancel₀ _ hv.ne']
    exact norm_integral_le_integral_norm _
  have hz' : ‖z‖ ≤ 2*ε*L := (le_of_mul_le_mul_right (by linarith only [hz,hmass] : ‖z‖*v ≤ (2*ε*L)*v) hv)
  have hB : MemLp B 2 torusHaar := (hf.sub (memLp_const z)).indicator hI.nullMeasurableSet
  have hzero : ∫ y, B y ∂torusHaar = 0 := by
    rw [show B = _ from rfl,integral_indicator hI,integral_sub hi.integrableOn (integrable_const _),setIntegral_const,Complex.real_smul]
    change _ - (v:ℂ)*((∫ y in I, f y ∂torusHaar)/(v:ℂ)) = 0
    have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp [hv'] <;> ring
  have hl1 : (∫ y, ‖B y‖ ∂torusHaar) ≤ 2*arcMass f I := by
    have he : (fun y => ‖B y‖) = I.indicator (fun y => ‖f y-z‖) := by
      funext y; by_cases hy : y ∈ I <;> simp [B,hy]
    rw [he,integral_indicator hI]
    apply (integral_mono (hi.sub (integrable_const z)).norm.integrableOn (hi.norm.add (integrable_const ‖z‖)).integrableOn (fun y => norm_sub_le _ _)).trans
    change (∫ x in I, ‖f x‖+‖z‖ ∂torusHaar) ≤ _
    rw [integral_add hi.norm.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
    change arcMass f I+v*‖z‖ ≤ _; linarith
  have hsharp := sharpAtom_pairing (mul_pos (by linarith : 0 < Γ) hd) (mul_le_mul_of_nonneg_right hΓ hd.le)
    hd.le hM hB hg hzero ((support_indicator_subset ..).trans hs) hgfar hbound
  have htail : ‖∫ x, ⟪B x,u x⟫_ℂ ∂torusHaar‖ ≤ (16*Real.pi/Γ*M)*arcMass f I := by
    apply hsharp.trans
    rw [show 8*Real.pi*d/(Γ*d) = 8*Real.pi/Γ by field_simp]
    have hΓpos : 0 < Γ := by linarith
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 8*Real.pi/Γ by positivity)) hM).trans_eq
    ring
  have hmean : ‖arcPair (fun _ => z) u I‖ ≤ Real.sqrt (2*ε*L*arcMass f I)*Real.sqrt (arcEnergy u I) := by
    apply (pairing_Cauchy (memLp_const (μ := torusHaar.restrict I) z) (hu.restrict I)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt; rw [setIntegral_const,smul_eq_mul]
    calc
      _ = ‖z‖*(v*‖z‖) := by dsimp [v]; ring
      _ ≤ ‖z‖*arcMass f I := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hz' (integral_nonneg (fun y => norm_nonneg _))
  have eq : arcPair f u I = (∫ x, ⟪B x,u x⟫_ℂ ∂torusHaar) + arcPair (fun _ => z) u I := by
    have H : (fun x => ⟪B x,u x⟫_ℂ) = I.indicator (fun x => ⟪f x-z,u x⟫_ℂ) := by
      funext x; by_cases hx : x ∈ I <;> simp [B,hx]
    rw [H,integral_indicator hI]; simp_rw [inner_sub_left]
    rw [integral_sub (pair_integrable hf hu).integrableOn (pair_integrable (memLp_const z) hu).integrableOn]
    dsimp [arcPair]; abel
  rw [eq]; linarith only [norm_add_le (∫ x, ⟪B x,u x⟫_ℂ ∂torusHaar) (arcPair (fun _ => z) u I),htail,hmean]

end Littlewood
