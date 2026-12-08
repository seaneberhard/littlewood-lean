module

public import Littlewood.WeightedAlignment
public import Littlewood.ChordProduct
public import Littlewood.BoundaryTest
public import Littlewood.ChainEnds

@[expose] public section

/-! Theorem 4.1 reduced to strict positivity on individual noninterval
diagrams. For an interval projection a nonempty residual string gives
two unit Fourier coefficients of the numerator. Testing against these
two characters costs only (4/π)², since their ratio depends on z alone. -/
noncomputable section
open Finset Filter MeasureTheory UnitAddTorus Littlewood.Diagrams
open scoped Classical ComplexConjugate
namespace Littlewood

private theorem step_character {e : Type*} [Fintype e] (B : Bool → e → ℤ) (n : ℤ) (x : UnitAddTorus e) :
    mFourier (n • B false) x=fourier n (torusMatrix B x false) := by
  have id (y : UnitAddTorus Bool) : mFourier (Pi.single false n) y=fourier n (y false) := by
    simp [mFourier,Fintype.prod_bool,Pi.single_apply,fourier_zero]
  rw [← id,torusMatrix_char]
  have eq : n • B false=fun j => ∑ i,(Pi.single false n : Bool → ℤ) i*B i j := by
    funext j; simp [Pi.single_apply,ite_mul,zsmul_eq_mul]
  rw [eq]

private theorem off_add_step {e : Type*} [Fintype e] (B : Bool → e → ℤ) (q : e → ℤ)
    (off : ∀ c,q ≠ dualMatrix B c) : ∀ c,q+B false ≠ dualMatrix B c := by
  intro c eq
  apply off (c-Pi.single false 1)
  funext j; have h := congrFun eq j
  simp only [Pi.add_apply,dualMatrix,Fintype.sum_bool,Pi.sub_apply,Pi.single_apply] at h ⊢
  simp; linear_combination h

private theorem numerator_norm (a b : ℤ) (y : UnitAddTorus Bool) :
    ‖fourier a (y false)-fourier b (y false)*fourier 1 (y true)‖=‖1-fourier 1 (shear (b-a) y true)‖ := by
  have phase : fourier 1 (shear (b-a) y true)=fourier 1 (y true)*fourier (b-a) (y false) := by
    simp [fourier_apply,shear,AddCircle.toCircle_add,Circle.coe_mul]
  have sum : fourier a (y false)*fourier (b-a) (y false)=fourier b (y false) := by rw [← fourier_add]; congr 2; abel
  have id : fourier a (y false)-fourier b (y false)*fourier 1 (y true)=
      fourier a (y false)*(1-fourier 1 (shear (b-a) y true)) := by rw [phase,← sum]; ring
  rw [id,norm_mul,norm_character,one_mul]

set_option maxHeartbeats 800000 in
theorem DefectSequence.noninterval_limit {u v r : ℕ} (D : DefectSequence u v) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (M : DefectIndex u v → Fin r → ℤ)
    (stable : ∀ c : DefectIndex u v → ℤ,∀ᶠ n in atTop,
      ((∑ i,c i*D.frequencies (φ n) i)=0 ↔ ∀ j,∑ i,c i*M i j=0))
    (mp : MeasurePreserving (torusMatrix (coreMatrix M)) (productHaar (Fin r)) (productHaar Bool))
    (nonpos : (∫ x : UnitAddTorus (Fin r),defectIncrement (torusMatrix M x) ∂productHaar (Fin r)) ≤ 0) :
    ¬(sitesDiagram ((resonantSites M).image (siteExponent M))).IsInterval := by
  intro interval
  let X := (resonantSites M).image (siteExponent M)
  let G := sitesDiagram X
  let B := coreMatrix M
  let U := torusMatrix B
  let z := B false
  let I := offSites M
  let w (s : DefectSite u v) := M (.inr s)
  let g := projectedModel M
  have gp : sitePolynomial X=resonantPolynomial M := D.diagram_polynomial φ hφ M stable
  have ge (y : UnitAddTorus Bool) : G.eval y=g y := by simp [G,Diagram.eval,sitesDiagram_sites,gp,g,projectedModel]
  have zero : resonantExcess M=0 := (D.diagram_energy φ hφ M stable).symm.trans (G.interval_energy_zero interval)
  have same := le_antisymm (nonpos.trans_eq zero.symm) (resonant_excess_le M mp)
  obtain ⟨s,hs⟩ := D.off_lattice_of_interval φ hφ M stable interval
  have sI : s ∈ I := mem_sdiff.mpr ⟨mem_univ _,hs⟩
  let wI (s : ↥I) := w s.val
  obtain ⟨i,j,n,hn,link,_,first,last⟩ := string_ends wI z (D.free_step φ M stable) ⟨s,sI⟩
  let p := w i.val
  let q := w j.val+z
  let α := siteWeight i.val
  let β := -siteWeight j.val
  have unit (l : DefectSite u v) : ‖siteWeight l‖=1 := by cases l <;> simp [siteWeight]
  have hα : ‖α‖=1 := unit _
  have hβ : ‖β‖=1 := by dsimp only [β]; rw [norm_neg,unit]
  have out (t : ↥I) : ∀ c,w t.val ≠ dualMatrix B c := fun c h =>
    (mem_sdiff.mp t.property).2 (mem_filter.mpr ⟨mem_univ _,c,h⟩)
  obtain ⟨a,b,eval⟩ := G.interval_evaluation interval
  let N : C(UnitAddTorus Bool,ℂ) :=
    ⟨fun y => fourier a (y false)-fourier b (y false)*fourier 1 (y true),
      ((fourier a).continuous.comp (continuous_apply false)).sub
      (((fourier b).continuous.comp (continuous_apply false)).mul ((fourier 1).continuous.comp (continuous_apply true)))⟩
  let Z : C(UnitAddTorus Bool,ℂ) := ⟨fun y => 1-fourier 1 (y false),continuous_const.sub ((fourier 1).continuous.comp (continuous_apply false))⟩
  let H : C(UnitAddTorus Bool,ℝ) := ⟨fun y => ‖α+β*fourier n (y false)‖,
    (continuous_const.add (continuous_const.mul ((fourier n).continuous.comp (continuous_apply false)))).norm⟩
  let P := boundaryPolynomial I siteWeight w z
  let C := N.comp (⟨U,torusMatrix_continuous B⟩ : C(_, _))
  let F := C+P
  have vanish (t : Fin r → ℤ) (ht : ∀ c,t ≠ dualMatrix B c) : charCoeff t C=0 := by
    rw [charCoeff_eq]
    exact off_lattice_orthogonality B mp t ht N (N.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have coef := endpoint_coefficients I siteWeight w z i.val j.val i.property j.property
    (D.limiting_sites_injective φ M stable).injOn (fun t ht => first ⟨t,ht⟩) (fun t ht => last ⟨t,ht⟩)
  have cf₁ : charCoeff p F=α := by change charCoeff p (C+P)=_; rw [map_add,vanish _ (out i),zero_add]; exact coef.1
  have cf₂ : charCoeff q F=β := by change charCoeff q (C+P)=_; rw [map_add,vanish _ (off_add_step B _ (out j)),zero_add]; exact coef.2
  have test := two_coefficient_test F p q α β hα hβ cf₁ cf₂
  have factor (x : UnitAddTorus (Fin r)) : ‖α*mFourier p x+β*mFourier q x‖=H (U x) := by
    change q=p+n • z at link
    rw [link,mFourier_add,step_character B]
    rw [show α*mFourier p x+β*(mFourier p x*fourier n (U x false))=mFourier p x*(α+β*fourier n (U x false)) by ring,
      norm_mul,show ‖mFourier p x‖=1 by simp [mFourier,norm_prod,fourier_apply,Circle.norm_coe],one_mul]; rfl
  simp_rw [factor] at test
  let weight : C(UnitAddTorus Bool,ℝ) := ⟨fun y => H y*‖Z y‖,H.continuous.mul Z.continuous.norm⟩
  have aligned := weighted_alignment M mp same weight
  let π₀ : UnitAddTorus Bool →+ Torus := Pi.evalAddMonoidHom _ false
  have pz : MeasurePreserving π₀ (productHaar Bool) torusHaar :=
    AddMonoidHom.measurePreserving (continuous_apply false) (fun t => ⟨fun _ => t,rfl⟩) (by simp)
  have pole : ∀ᵐ x ∂productHaar (Fin r),Z (U x) ≠ 0 := mp.quasiMeasurePreserving.ae (pz.quasiMeasurePreserving.ae nonzero_character_ae)
  have regular (x : UnitAddTorus (Fin r)) (hz : Z (U x) ≠ 0) : Z (U x)*g (U x)=N (U x) := by
    rw [← ge,eval _ hz,mul_comm]; exact div_mul_cancel₀ _ hz
  have full (x : UnitAddTorus (Fin r)) : F x=N (U x)+Z (U x)*offSum M x := by
    change N (U x)+boundaryPolynomial I siteWeight w z x=_
    rw [boundaryPolynomial_eval,← coordinate_char B false x]; rfl
  have balance : (∫ x,H (U x)*‖F x‖-H (U x)*‖N (U x)‖ ∂productHaar (Fin r))=0 := by
    apply Eq.trans _ aligned
    apply integral_congr_ae; filter_upwards [pole] with x hx
    rw [full,← regular x hx,← mul_add,norm_mul,norm_mul]; change _=(H (U x)*‖Z (U x)‖)*_
    ring
  have hi (f : C(UnitAddTorus (Fin r),ℂ)) : Integrable (fun x => H (U x)*‖f x‖) (productHaar (Fin r)) :=
    ((H.continuous.comp (torusMatrix_continuous B)).mul f.continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x,H (U x)*‖F x‖-H (U x)*‖C x‖ ∂productHaar (Fin r))=0 at balance
  rw [integral_sub (hi F) (hi C),sub_eq_zero] at balance
  rw [balance] at test
  have pull := integral_pullback mp (g := fun y => H y*‖N y‖) (H.continuous.mul N.continuous.norm).aestronglyMeasurable
  change 2 ≤ ∫ x,H (U x)*‖N (U x)‖ ∂productHaar (Fin r) at test
  rw [pull] at test
  have normN (y : UnitAddTorus Bool) : ‖N y‖=‖1-fourier 1 (shear (b-a) y true)‖ := numerator_norm a b y
  simp_rw [normN] at test
  exact (not_le_of_gt chord_product_lt_two) (test.trans_eq (chord_product n (b-a) hn.ne' α β hα hβ))

/-- The qualitative positivity half of Proposition 4.9 suffices to prove
the uniform gap in Theorem 4.1, through compactness of defect sequences. -/
theorem exact_gap_of_diagram_positivity (gr : PrimeGreenRuzsa)
    (positive : ∀ G : Diagram,¬G.IsInterval → 0<G.energy) : ExactGap := by
  by_contra bad
  obtain ⟨a,b,⟨D⟩⟩ := defect_sequence_of_no_gap gr bad
  obtain ⟨φ,r,M,hφ,stable,mp,_,nonpos⟩ := D.limit_excess
  have h := positive _ (D.noninterval_limit φ hφ M stable mp nonpos)
  exact (not_le_of_gt h) (((D.diagram_energy φ hφ M stable).le.trans (resonant_excess_le M mp)).trans nonpos)

end Littlewood
