module

public import Littlewood.DiagramFacePencil
public import Littlewood.DiagramModelLaws
public import Littlewood.DiagramChordBand

@[expose] public section

/-! The model dichotomy and Mahler floors in Proposition 4.13(b,c). -/
noncomputable section
open MeasureTheory Real Polynomial Filter Finset
open scoped Classical
namespace Littlewood.Diagrams

def FaceModel.signal (m : FaceModel) (T : ℝ) :=
  geometricMean torusHaar (fun v : Torus => twoTerm T ‖1-fourier 1 v‖ (m.other v))

def FaceModel.remainder (m : FaceModel) (T : ℝ) :=
  geometricMean torusHaar (fun v : Torus => T/(T+(‖1-fourier 1 v‖+m.other v)^2))

def FaceModel.squaredMaximum (m : FaceModel) :=
  geometricMean torusHaar (fun v : Torus => (max ‖1-fourier 1 v‖ (m.other v))^2)

private theorem model_means {f g : Torus → ℝ} {m : FaceModel} (law : m.Law f g) {T : ℝ} (ht : 0<T) :
    geometricMean torusHaar (fun v => twoTerm T (f v) (g v))=m.signal T ∧
    geometricMean torusHaar (fun v => T/(T+(f v+g v)^2))=m.remainder T := by
  obtain ⟨τ,mp,order⟩ := law
  let Y (x : Torus) := twoTerm T ‖1-fourier 1 x‖ (m.other x)
  let U (x : Torus) := T/(T+(‖1-fourier 1 x‖+m.other x)^2)
  have yc : Continuous Y := by dsimp [Y,twoTerm]; fun_prop
  have yp (x) : 0<Y x := by dsimp [Y,twoTerm]; positivity
  have uc : Continuous U := by dsimp [U]; fun_prop (disch := intro x; positivity)
  have up (x) : 0<U x := div_pos ht (add_pos_of_pos_of_nonneg ht (sq_nonneg _))
  have eq (x) : twoTerm T (f x) (g x)=Y (τ x) ∧ T/(T+(f x+g x)^2)=U (τ x) := by
    rcases order with o|o <;> obtain ⟨l,r⟩ := o x
    · rw [l,r]; exact ⟨rfl,rfl⟩
    · rw [l,r]
      exact ⟨twoTerm_swap ..,by dsimp only [U]; rw [add_comm (m.other (τ x))]⟩
  simp_rw [fun x => (eq x).1,fun x => (eq x).2]
  constructor
  · exact (circle_mean_after_rotation τ mp yc yp).trans (circle_mean_after_rotation id (MeasurePreserving.id torusHaar) yc yp).symm
  · exact (circle_mean_after_rotation τ mp uc up).trans (circle_mean_after_rotation id (MeasurePreserving.id torusHaar) uc up).symm

private theorem coeff_signed (P : SignedFace) (i : ℕ) : P.poly.coeff i=0 ∨ P.poly.coeff i=1 ∨ P.poly.coeff i= -1 := by
  by_cases h : i ∈ P.poly.support
  · exact Or.inr (P.units i h)
  · exact Or.inl (notMem_support_iff.mp h)

private theorem constant_nz (P : SignedFace) : P.poly.coeff 0 ≠ 0 := by
  rcases P.constant_unit with h|h <;> omega

private theorem top_nonzero (P Q : SignedFace) :
    P.poly.coeff (pencilDegree P Q) ≠ 0 ∨ Q.poly.coeff (pencilDegree P Q) ≠ 0 := by
  have active (R : SignedFace) : R.poly ≠ 0 := fun z => constant_nz R (by simp [z])
  rcases le_total P.poly.natDegree Q.poly.natDegree with le|le
  · exact Or.inr (by rw [pencilDegree,max_eq_right le]; exact leadingCoeff_ne_zero.mpr (active Q))
  · exact Or.inl (by rw [pencilDegree,max_eq_left le]; exact leadingCoeff_ne_zero.mpr (active P))

private theorem sparse_value (P : SignedFace) {n : ℕ} (nz : 0<n) (incl : P.poly.support ⊆ {0,n}) (v : Torus) :
    P.value v=(P.poly.coeff 0:ℂ)+(P.poly.coeff n:ℂ)*fourier (n:ℤ) v := by
  have ep := P.poly.as_sum_support_C_mul_X_pow
  rw [sum_subset incl (fun j _ no => by rw [notMem_support_iff.mp no]; simp),
    sum_insert (by simpa using nz.ne),sum_singleton,pow_zero,mul_one] at ep
  unfold SignedFace.value; nth_rw 1 [ep]; rw [character_nat]; simp

/-- The direct branch gives a common Haar parametrization of the model
pair, up to a fixed exchange. In the other branch the same model works at every scale. -/
theorem SignedFace.model_alternative (P Q : SignedFace) (nterms : 2 ≤ Q.poly.support.card) :
    (∃ m : FaceModel, m.Law (fun v => ‖P.value v‖) (fun v => ‖Q.value v‖)) ∨
    ∃ m : FaceModel, ∀ {T : ℝ}, 0<T → m.signal T + m.remainder T ≤
      geometricMean torusHaar (fun v => twoTerm T ‖P.value v‖ ‖Q.value v‖) := by
  let n := pencilDegree P Q
  have top := top_nonzero P Q
  have pos : 0<n := by
    have n₁ := Q.poly.card_supp_le_succ_natDegree
    have n₂ : Q.poly.natDegree ≤ n := le_max_right ..; omega
  by_cases inside : (pencilInterior P Q).Nonempty
  · obtain ⟨m,law⟩ := linear_face_models (d := 1) (by decide)
      (coeff_signed P 0) (coeff_signed Q 0) (coeff_signed P n) (coeff_signed Q n)
      (Or.inl (constant_nz P)) top (Or.inl ⟨constant_nz P,constant_nz Q⟩)
    have e : m.Law (fun v => ‖pencilCoeff P Q 0 v‖) (fun v => ‖pencilCoeff P Q n v‖) := by
      simpa only [pencilCoeff,Nat.cast_one] using law
    refine Or.inr ⟨m,fun {T} ht => ?_⟩
    have h := pencil_interior_estimate P Q inside ht
    obtain ⟨a,b⟩ := model_means e ht
    rw [← a,← b]; exact h
  · have bounds (j : ℕ) (hj : j ∈ P.poly.support ∪ Q.poly.support) : j ∈ ({0,n} : Finset ℕ) := by
      have upper : j ≤ n := by
        rcases mem_union.mp hj with p|q
        · exact (le_natDegree_of_mem_supp j p).trans (le_max_left ..)
        · exact (le_natDegree_of_mem_supp j q).trans (le_max_right ..)
      simp only [mem_insert,mem_singleton]
      by_contra! none
      exact inside ⟨j,mem_filter.mpr ⟨hj,by omega,by omega⟩⟩
    have p := sparse_value P pos (fun j hj => bounds j (mem_union_left _ hj))
    have q := sparse_value Q pos (fun j hj => bounds j (mem_union_right _ hj))
    obtain ⟨m,h⟩ := linear_face_models pos (coeff_signed P 0) (coeff_signed P n)
      (coeff_signed Q 0) (coeff_signed Q n) (Or.inl (constant_nz P)) (Or.inl (constant_nz Q))
      (top.imp (fun l => ⟨constant_nz P,l⟩) (fun r => ⟨constant_nz Q,r⟩))
    exact Or.inl ⟨m,by simpa only [p,q] using h⟩

/-- Proposition 4.13(c). One fixed model supplies the zero-scale bound and
all positive-scale bounds for the original wide diagram. -/
theorem Diagram.wide_model_floors (G : Diagram) (wide : G.Wide) :
    ∃ m : FaceModel, m.squaredMaximum ≤ G.sqMahler ∧
      ∀ {T : ℝ}, 0<T → m.signal T+m.remainder T ≤ G.regularizedMahler T := by
  obtain ⟨P,Q,H,terms,comp⟩ := G.wide_edge_comparison wide
  have pos_scales : ∃ m : FaceModel, ∀ {T : ℝ}, 0<T → m.signal T+m.remainder T ≤ G.regularizedMahler T := by
    rcases P.model_alternative Q terms with ⟨m,law⟩|⟨m,interior⟩
    · refine ⟨m,fun {T} ht => ?_⟩
      obtain ⟨a,b⟩ := model_means law ht
      rw [← a,← b]; exact comp.positive_floor ht
    · refine ⟨m,fun {T} ht => (interior ht).trans ?_⟩
      exact (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (comp.positive_floor ht)
  obtain ⟨m,bound⟩ := pos_scales
  refine ⟨m,?_,bound⟩
  apply G.mahler_floor_of_signals (continuous_const.sub (fourier 1).continuous).norm m.other_continuous
    (fun _ => norm_nonneg _) (fun v => by cases m <;> simp [FaceModel.other,norm_nonneg])
  intro T ht
  exact (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (bound ht)

end Littlewood.Diagrams
