module

public import Littlewood.LimitLattice
public import Littlewood.TorusRigidity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Weak limits of the laws of integer frequency vectors. Every
stabilized relation matrix parametrizes the limiting law by Haar
measure on a finite dimensional torus. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus
open scoped Topology
namespace Littlewood

local instance : MeasureSpace Torus := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure Torus) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def torusMatrix {d e : Type*} [Fintype e] (M : d → e → ℤ) (x : UnitAddTorus e) : UnitAddTorus d :=
  fun i => ∑ j,M i j • x j

theorem torusMatrix_continuous {d e : Type*} [Fintype e] (M : d → e → ℤ) :
    Continuous (torusMatrix M) := continuous_pi (fun _ => continuous_finsetSum _ (fun j _ => (continuous_apply j).zsmul _))

private theorem char_sum {ι : Type*} (I : Finset ι) (a : ι → Torus) :
    fourier 1 (∑ i ∈ I,a i)=∏ i ∈ I,fourier 1 (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi h => rw [sum_insert hi,prod_insert hi,← h]; simp [fourier_apply,AddCircle.toCircle_add,Circle.coe_mul]

private theorem char_dot {d : Type*} [Fintype d] (c : d → ℤ) (x : UnitAddTorus d) :
    mFourier c x=fourier 1 (∑ i,c i • x i) := by
  rw [char_sum]; simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,one_zsmul]

theorem torusMatrix_char {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ) (c : d → ℤ) (x : UnitAddTorus e) :
    mFourier c (torusMatrix M x)=mFourier (fun j => ∑ i,c i*M i j) x := by
  rw [char_dot,char_dot]; apply congrArg (fourier 1)
  simp only [torusMatrix,Finset.smul_sum,Finset.sum_smul,mul_smul]
  exact sum_comm

private theorem integral_char (n : ℤ) : (∫ x : Torus,fourier n x ∂AddCircle.haarAddCircle)=if n=0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ))) 0 n
  simpa only [fourierLp,ContinuousMap.inner_toLp,fourier_zero,ContinuousMap.one_apply,map_one,one_mul,mul_one,eq_comm (a := (0:ℤ))] using h

theorem integral_matrix_char {d e : Type*} [Fintype d] [Fintype e] (M : d → e → ℤ) (c : d → ℤ) :
    (∫ x : UnitAddTorus e,mFourier c (torusMatrix M x) ∂Measure.pi (fun _ => AddCircle.haarAddCircle))=
      if ∀ j,∑ i,c i*M i j=0 then 1 else 0 := by
  classical
  simp_rw [torusMatrix_char]
  rw [mFourier,ContinuousMap.coe_mk]
  change (∫ x : UnitAddTorus e, (∏ j,fourier (∑ i,c i*M i j) (x j)) ∂Measure.pi (fun _ => AddCircle.haarAddCircle))=_
  rw [integral_fintype_prod_eq_prod (fun j (x : Torus) => fourier (∑ i, c i * M i j) x) (μ := fun _ => AddCircle.haarAddCircle)]
  change (∏ j,(∫ x : Torus,fourier (∑ i,c i*M i j) x ∂AddCircle.haarAddCircle))=_
  simp_rw [integral_char]
  split_ifs with all
  · simp [all]
  · obtain ⟨j,hj⟩ := not_forall.mp all
    exact prod_eq_zero (mem_univ j) (if_neg hj)

private theorem line_char {d : Type*} [Fintype d] (v c : d → ℤ) (x : Torus) :
    mFourier c (fun i => v i • x)=fourier (∑ i,c i*v i) x := by
  rw [char_dot,fourier_apply,fourier_apply,one_zsmul,Finset.sum_smul]
  simp only [mul_smul]

private theorem test_diff {α β : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [CompactSpace α]
    [TopologicalSpace β] [CompactSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : C(β,ℂ)) (u : α → β) (hu : Continuous u) :
    dist (∫ x,f (u x) ∂μ) (∫ x,g (u x) ∂μ) ≤ dist f g := by
  have cont (h : C(β,ℂ)) : Integrable (fun x => h (u x)) μ := (h.continuous.comp hu).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm,← integral_sub (cont f) (cont g),dist_eq_norm]
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const ‖f-g‖)
    (Filter.Eventually.of_forall fun x => (f-g).norm_coe_le_norm (u x))).trans_eq (by simp)

theorem torus_law_of_relations {d e : Type*} [Fintype d] [Fintype e]
    (v : ℕ → d → ℤ) (M : d → e → ℤ)
    (stabilizes : ∀ c : d → ℤ,∀ᶠ n in atTop,((∑ i,c i*v n i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (f : C(UnitAddTorus d,ℂ)) :
    Tendsto (fun n => ∫ x : Torus,f (fun i => v n i • x) ∂AddCircle.haarAddCircle) atTop
      (𝓝 (∫ x : UnitAddTorus e,f (torusMatrix M x) ∂Measure.pi (fun _ => AddCircle.haarAddCircle))) := by
  classical
  let μ : Measure (UnitAddTorus e) := Measure.pi (fun _ => AddCircle.haarAddCircle)
  let A (n : ℕ) (h : C(UnitAddTorus d,ℂ)) := ∫ x : Torus,h (fun i => v n i • x) ∂AddCircle.haarAddCircle
  let B (h : C(UnitAddTorus d,ℂ)) := ∫ x,h (torusMatrix M x) ∂μ
  have vcont (n : ℕ) : Continuous (fun x : Torus => fun i => v n i • x) := continuous_pi (fun i => continuous_id.zsmul _)
  have mon (c : d → ℤ) : ∀ᶠ n in atTop,A n (mFourier c)=B (mFourier c) := by
    filter_upwards [stabilizes c] with n hn
    dsimp only [A,B,μ]; simp_rw [line_char]; rw [integral_char,integral_matrix_char,if_congr hn rfl rfl]
  have poly (g : C(UnitAddTorus d,ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range mFourier)) :
      ∀ᶠ n in atTop,A n g=B g := by
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    have all := (Filter.eventually_all_finset a.support).mpr fun i _ => mon i
    filter_upwards [all] with n hn
    rw [← ha]
    dsimp only [A,B,Finsupp.sum]
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have ii (h : C(UnitAddTorus d,ℂ)) : Integrable (fun x : Torus => h (fun i => v n i • x)) AddCircle.haarAddCircle := (h.continuous.comp (vcont n)).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
    have jj (h : C(UnitAddTorus d,ℂ)) : Integrable (fun x => h (torusMatrix M x)) μ := (h.continuous.comp (torusMatrix_continuous M)).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun i _ => (ii (mFourier i)).const_mul (a i)),integral_finsetSum _ (fun i _ => (jj (mFourier i)).const_mul (a i))]
    simp_rw [integral_const_mul]
    exact sum_congr rfl fun i hi => congrArg (a i * ·) (hn i hi)
  change Tendsto (fun n => A n f) atTop (𝓝 (B f))
  apply Metric.tendsto_nhds.mpr; intro ε he
  have cls : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := d))) : Set C(UnitAddTorus d,ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨g,hg,near⟩ := Metric.mem_closure_iff.mp cls (ε/3) (by positivity)
  filter_upwards [poly g hg] with n eq
  have x := test_diff AddCircle.haarAddCircle f g _ (vcont n)
  have y := test_diff μ g f _ (torusMatrix_continuous M)
  change dist (A n f) (A n g) ≤ _ at x
  change dist (B g) (B f) ≤ _ at y
  rw [dist_comm g f] at y
  apply (dist_triangle (A n f) (A n g) (B f)).trans_lt
  rw [eq] at x ⊢; linarith only [x,y,near,he]

theorem subsequential_torus_law {d : Type*} [Fintype d] (v : ℕ → d → ℤ) :
    ∃ (φ : ℕ → ℕ) (r : ℕ) (M : d → Fin r → ℤ),StrictMono φ ∧
      (∀ c : d → ℤ,∀ᶠ n in atTop,((∑ i,c i*v (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0)) ∧
      ∀ f : C(UnitAddTorus d,ℂ), Tendsto (fun n => ∫ x : Torus,f (fun i => v (φ n) i • x) ∂AddCircle.haarAddCircle)
        atTop (𝓝 (∫ x : UnitAddTorus (Fin r),f (torusMatrix M x) ∂Measure.pi (fun _ => AddCircle.haarAddCircle))) := by
  obtain ⟨φ,r,M,hφ,ev⟩ := stabilized_frequency_matrix v
  exact ⟨φ,r,M,hφ,ev,torus_law_of_relations _ M ev⟩

end Littlewood
