module

public import Littlewood.DefectSpectrum

@[expose] public section

/-! Equation (4.3). Any counterexample sequence gives a genuine
limiting torus with uniform independent endpoint coordinates and
nonpositive integrated excess. -/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped Topology
namespace Littlewood

private theorem endpoint_pair_law {a b : ℕ} (D : DefectSequence a b) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (f : C(UnitAddTorus Bool,ℝ)) :
    Tendsto (fun n => ∫ x : Torus,f (fun i : Bool => D.frequencies (φ n) (.inl i) • x) ∂AddCircle.haarAddCircle)
      atTop (𝓝 (∫ x : UnitAddTorus Bool,f x ∂Measure.pi (fun _ => AddCircle.haarAddCircle))) := by
  let v (n : ℕ) (i : Bool) := D.frequencies (φ n) (.inl i)
  let M (i j : Bool) : ℤ := if i=j then 1 else 0
  have id (x : UnitAddTorus Bool) : torusMatrix M x=x := by ext i; simp [torusMatrix,M]
  have rel (c : Bool → ℤ) : ∀ᶠ n in atTop,((∑ i,c i*v n i)=0 ↔ ∀ j,∑ i,c i*M i j=0) := by
    filter_upwards [eventually_gt_atTop (c false).natAbs] with n hn
    let p := D.cores (φ n)
    have big : |c false| < (p.length:ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hn.trans_le ((hφ.id_le n).trans (D.large _))
    have step : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
    have eq : (∑ i,c i*v n i)=(c false+c true*p.length)*p.step := by
      rw [Fintype.sum_bool]; change c true*((p.length:ℤ)*p.step)+c false*p.step=_; ring
    simp only [eq,mul_eq_zero,step,or_false,M,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    constructor
    · intro e
      have z : c true=0 := by
        by_contra nz
        have one : (1:ℤ) ≤ |c true| := by have := abs_pos.mpr nz; omega
        have mag := mul_le_mul_of_nonneg_right one (Int.natCast_nonneg p.length)
        rw [one_mul,← abs_of_nonneg (Int.natCast_nonneg p.length),← abs_mul] at mag
        rw [show c true*(p.length:ℤ)= -c false by omega,abs_neg] at mag; rw [abs_of_nonneg (Int.natCast_nonneg p.length)] at mag; omega
      intro j; cases j <;> simp_all
    · intro h; simp [h]
  have lim := real_torus_law v M rel f
  simpa only [id] using lim

/-- The limiting inequality of the paper, with the same subsequence
providing the exact integer relations and the joint endpoint law. -/
theorem DefectSequence.limit_excess {a b : ℕ} (D : DefectSequence a b) :
    ∃ (φ : ℕ → ℕ) (r : ℕ) (M : DefectIndex a b → Fin r → ℤ),StrictMono φ ∧
      (∀ c : DefectIndex a b → ℤ,∀ᶠ n in atTop,
        ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) ∧
      MeasurePreserving (fun x i => torusMatrix M x (.inl i)) (Measure.pi (fun _ => AddCircle.haarAddCircle))
        (Measure.pi (fun _ : Bool => (AddCircle.haarAddCircle : Measure Torus))) ∧
      let E := ∫ x : UnitAddTorus (Fin r),defectIncrement (torusMatrix M x) ∂Measure.pi (fun _ => AddCircle.haarAddCircle)
      Tendsto (fun n => fourierL1 (D.sets (φ n))-fourierL1 (interval (D.sets (φ n)).card)) atTop (𝓝 E) ∧ E ≤ 0 := by
  obtain ⟨φ,r,M,hφ,ev⟩ := stabilized_frequency_matrix D.frequencies
  let v (n : ℕ) := D.frequencies (φ n)
  let line (n : ℕ) (x : Torus) : UnitAddTorus (DefectIndex a b) := fun i => v n i • x
  let μ : Measure (UnitAddTorus (Fin r)) := Measure.pi (fun _ => AddCircle.haarAddCircle)
  have weak := real_torus_law v M ev
  have pair := projected_limit_law AddCircle.haarAddCircle μ _ line (torusMatrix M) (torusMatrix_continuous M)
    (fun x i => x (.inl i)) (continuous_pi (fun (i : Bool) => continuous_apply (Sum.inl i : DefectIndex a b))) weak (endpoint_pair_law D φ hφ)
  refine ⟨φ,r,M,hφ,ev,pair,?_⟩
  intro E
  have marg := frequency_marginal v M ev (.inl false)
    (fun n => by change ((D.cores (φ n)).step:ℤ) ≠ 0; exact_mod_cast (D.cores _).step_pos.ne')
  have pole := marg.quasiMeasurePreserving.ae nonzero_character_ae
  have lim := normIncrement_weak_limit AddCircle.haarAddCircle μ line (torusMatrix M)
    (fun n => continuous_pi (fun i => continuous_id.zsmul _)) (torusMatrix_continuous M) weak
    (endpointChord true) (endpointChord false) (defectCharacters a b) pole
  change Tendsto (fun n => ∫ x : Torus,defectIncrement (line n x) ∂AddCircle.haarAddCircle) atTop (𝓝 E) at lim
  have core : Tendsto (fun n => fourierL1 (D.sets (φ n))-fourierL1 (interval (D.cores (φ n)).length)) atTop (𝓝 E) :=
    lim.congr (fun n => D.increment_identity _)
  have total := core.sub (D.interval_shift_tendsto.comp hφ.tendsto_atTop)
  rw [sub_zero] at total
  have total' : Tendsto (fun n => fourierL1 (D.sets (φ n))-fourierL1 (interval (D.sets (φ n)).card)) atTop (𝓝 E) :=
    total.congr (fun n => by dsimp only [Function.comp_apply]; ring)
  refine ⟨total',?_⟩
  have upper : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_apply, Function.comp_def] using tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' total' upper (fun n => by linarith only [D.near (φ n)])

end Littlewood
