module

public import Littlewood.StripCoordinates
public import Littlewood.IntervalEnergy
public import Littlewood.SimpleRayRows
public import Littlewood.DiagramPhase

@[expose] public section

/-! The simple-ray normal form and the first weighted energy comparison in Lemma 4.11. -/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Littlewood.Diagrams
namespace SimpleRay

def model (z v : Torus) : ℂ := (1-fourier 1 v)/(1-fourier 1 z)

def extraSum (X : Finset (ℤ×ℤ)) (z v : Torus) : ℂ :=
  ∑ p ∈ X,fourier p.1 z*fourier p.2 v

def excess (X : Finset (ℤ×ℤ)) (z v : Torus) : ℝ :=
  ‖model z v+extraSum X z v‖-‖model z v‖

private theorem regular {E : Type*} [NormedAddCommGroup E] {f : Torus → E} (fc : Continuous f) :
    Integrable f torusHaar := fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sum_continuous (X : Finset (ℤ×ℤ)) (z : Torus) : Continuous (extraSum X z) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (fourier p.2).continuous

private theorem multiplier_mean (X : Finset (ℤ×ℤ)) (off : ∀ p ∈ X, p.2 ≠ 0 ∧ p.2 ≠ 1) (z : Torus) :
    (∫ v : Torus,(1-fourier (-1) v)*extraSum X z v ∂torusHaar)=0 := by
  have mean (k : ℤ) (hk : k ≠ 0) : (∫ v : Torus,fourier k v ∂torusHaar)=0 := by
    have orth := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ))) 0 k
    simpa only [fourierLp,ContinuousMap.inner_toLp,fourier_zero,ContinuousMap.one_apply,map_one,one_mul,mul_one,if_neg (Ne.symm hk),if_neg hk] using orth
  let term (p : ℤ×ℤ) (v : Torus) := fourier p.1 z*(fourier p.2 v-fourier ((-1:ℤ)+p.2) v)
  have eq (v : Torus) : (1-fourier (-1) v)*extraSum X z v=∑ p ∈ X,term p v := by
    unfold extraSum; rw [mul_sum]; apply sum_congr rfl; intro p _
    dsimp only [term]; rw [fourier_add]; ring
  simp_rw [eq]
  have ti (p : ℤ×ℤ) : Integrable (term p) torusHaar := regular (continuous_const.mul ((fourier p.2).continuous.sub (fourier (-1+p.2)).continuous))
  rw [integral_finsetSum X (fun p _ => ti p)]
  apply sum_eq_zero; intro p hp
  obtain ⟨h0,h1⟩ := off p hp
  dsimp only [term]; rw [integral_const_mul,integral_sub (regular (fourier p.2).continuous) (regular (fourier (-1+p.2)).continuous),
    mean _ h0,mean _ (by omega),sub_self,mul_zero]

/-- The part of the excess weighted by the chord is nonnegative on every horizontal fibre. -/
theorem chord_weighted_excess (X : Finset (ℤ×ℤ)) (off : ∀ p ∈ X, p.2 ≠ 0 ∧ p.2 ≠ 1) (z : Torus) :
    0 ≤ ∫ v : Torus,chord v/2*excess X z v ∂torusHaar := by
  let u := conj (normPhase (1-fourier 1 z))/2
  let t (v : Torus) := u*((1-fourier (-1) v)*extraSum X z v)
  have tc : Continuous t := continuous_const.mul ((continuous_const.sub (fourier (-1)).continuous).mul (sum_continuous X z))
  have mean : (∫ v : Torus,(t v).re ∂torusHaar)=0 := by
    calc
      _ = (∫ v,t v ∂torusHaar).re := integral_re (regular tc)
      _ = _ := by dsimp only [t]; rw [integral_const_mul,multiplier_mean X off z,mul_zero,Complex.zero_re]
  have phase (v : Torus) : (chord v:ℂ)*normPhase (1-fourier 1 v)=1-fourier (-1) v := by
    by_cases zero : 1-fourier 1 v=0
    · have h : fourier 1 v=1 := (sub_eq_zero.mp zero).symm
      rw [show fourier (-1) v=conj (fourier 1 v) from fourier_neg,h,map_one,sub_self]; simp [chord,h]
    · have nz := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr zero)
      rw [chord,normPhase,← mul_div_assoc,mul_div_cancel_left₀ _ nz,map_sub,map_one,show fourier (-1) v=conj (fourier 1 v) from fourier_neg]
  have bound (v : Torus) : (t v).re ≤ chord v/2*excess X z v := by
    have eq : t v=((chord v/2:ℝ):ℂ)*(normPhase (model z v)*extraSum X z v) := by
      dsimp only [model,t,u]; rw [normPhase_div,Complex.ofReal_div,Complex.ofReal_ofNat,← phase]
      ring
    rw [eq,Complex.re_ofReal_mul]; exact mul_le_mul_of_nonneg_left (normPhase_lower ..) (by unfold chord; positivity)
  have mc : Continuous (model z) := (continuous_const.sub (fourier 1).continuous).div_const _
  have ec : Continuous (excess X z) := ((mc.add (sum_continuous X z)).norm.sub mc.norm)
  rw [← mean]; exact integral_mono (regular (Complex.continuous_re.comp tc))
    (regular (((continuous_const.sub (fourier 1).continuous).norm.div_const 2).mul ec)) bound

private theorem presentation (G : Diagram) {a b : ℤ}
    (ha : ∀ k,G.α.coeff k=true ↔ a ≤ k) (hb : ∀ k,G.β.coeff k=true ↔ b ≤ k) :
    let transform := fun p : ℤ×ℤ => (p.1+(a-b)*p.2-a,p.2)
    let X := G.extra.image transform
    ∀ z v : Torus,1-fourier 1 z ≠ 0 →
      G.eval (edgeCoords 1 (a-b) 0 1 (v,z))=fourier a z*(model z v+extraSum X z v) := by
  intro transform X z v hz
  let y := edgeCoords 1 (a-b) 0 1 (v,z)
  have yz : y false=z := by simp [y,edgeCoords]
  have yv : fourier 1 (y true)=fourier (a-b) z*fourier 1 v := by simp [y,edgeCoords,fourier_apply,AddCircle.toCircle_add,Circle.coe_mul]
  have h := Strip.with_extra G ha hb y (yz ▸ hz); rw [yz,yv] at h
  have r : fourier b z*fourier (a-b) z=fourier a z := by rw [← fourier_add]; congr 2; abel
  have waves : ∑ p ∈ G.extra,faceWave p y=fourier a z*extraSum X z v := by
    dsimp only [extraSum,X]; rw [sum_image,mul_sum]
    · apply sum_congr rfl; intro p _
      rw [faceWave_edgeCoords]; simp only [transform,level,one_mul,zero_mul,zero_add]
      have add : fourier a z*fourier (p.1+(a-b)*p.2-a) z=fourier (p.1+(a-b)*p.2) z := by rw [← fourier_add]; congr 2; abel
      rw [← mul_assoc,add]
    · intro p _ q _ e; have l := congrArg Prod.fst e; have r := congrArg Prod.snd e
      dsimp only [transform] at l r; exact Prod.ext (by rw [r] at l; omega) r
  change G.eval y=_; rw [h,waves,← mul_assoc,r,model]; ring

end SimpleRay

/-- In the normalized simple-ray coordinates the full energy dominates the
part weighted by ψ=1−ℓ/2, as used in the proof of Lemma 4.11. -/
theorem Diagram.simple_ray_energy (G : Diagram) {a b : ℤ}
    (ha : ∀ k,G.α.coeff k=true ↔ a ≤ k) (hb : ∀ k,G.β.coeff k=true ↔ b ≤ k) :
    let X := G.extra.image (fun p => (p.1+(a-b)*p.2-a,p.2))
    G.energy=(∫ z : Torus,∫ v : Torus,SimpleRay.excess X z v ∂torusHaar ∂torusHaar) ∧
      (∫ z : Torus,∫ v : Torus,rowWeight v*SimpleRay.excess X z v ∂torusHaar ∂torusHaar) ≤ G.energy := by
  intro X
  let H : Diagram := ⟨G.α,G.β,∅,by simp⟩
  have intv : H.IsInterval := ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  let T (w : UnitAddTorus Bool) := ‖G.eval w‖-‖H.eval w‖
  have diff (w : UnitAddTorus Bool) : T w=(‖G.eval w‖-‖intervalModel w‖)-(‖H.eval w‖-‖intervalModel w‖) := by dsimp [T]; ring
  have ti : Integrable T (productHaar Bool) := (G.integrable_excess.sub H.integrable_excess).congr (.of_forall fun w => (diff w).symm)
  have eT : ∫ w,T w ∂productHaar Bool=G.energy := by
    simp_rw [diff]; rw [integral_sub G.integrable_excess H.integrable_excess]
    change G.energy-H.energy=_; rw [H.interval_energy_zero intv,sub_zero]
  let φ := edgeCoords 1 (a-b) 0 1
  let F (y : Torus×Torus) := SimpleRay.excess X y.2 y.1
  have mp := edgeCoords_preserves (p := 1) (q := a-b) (r := 0) (s := 1) (by ring)
  have clean : (fun y => T (φ y))=ᵐ[torusHaar.prod torusHaar] F := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := torusHaar)).ae nonzero_character_ae] with y hy
    obtain ⟨v,z⟩ := y
    have g := SimpleRay.presentation G ha hb z v hy
    have h := SimpleRay.presentation H ha hb z v hy
    change ‖G.eval (φ (v,z))‖-‖H.eval (φ (v,z))‖=SimpleRay.excess X z v
    dsimp only [φ]; rw [g,h,norm_mul,norm_mul,norm_character,one_mul,one_mul]
    simp [X,SimpleRay.excess,SimpleRay.extraSum,H]
  have fi : Integrable F (torusHaar.prod torusHaar) := ((mp.integrable_comp ti.aestronglyMeasurable).mpr ti).congr clean
  have energy : G.energy=∫ z : Torus,∫ v : Torus,SimpleRay.excess X z v ∂torusHaar ∂torusHaar := by
    rw [← eT,← integral_pullback mp ti.aestronglyMeasurable,integral_congr_ae clean,integral_prod_symm F fi]
  refine ⟨energy,?_⟩; rw [energy]
  have wc : Continuous rowWeight := continuous_const.sub ((continuous_const.sub (fourier 1).continuous).norm.div_const 2)
  let W (y : Torus×Torus) := rowWeight y.1*F y
  have wi : Integrable W (torusHaar.prod torusHaar) := by
    apply fi.bdd_mul (c := 1) (wc.comp continuous_fst).aestronglyMeasurable
    apply ae_of_all; intro y
    have h := norm_sub_le (1:ℂ) (fourier 1 y.1)
    rw [norm_one,norm_character] at h
    change |1-‖1-fourier 1 y.1‖/2| ≤ 1
    rw [abs_le]; constructor <;> linarith only [h,norm_nonneg (1-fourier 1 y.1)]
  apply integral_mono wi.integral_prod_right fi.integral_prod_right
  intro z
  have off (p) (hp : p ∈ X) : p.2 ≠ 0 ∧ p.2 ≠ 1 := by obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact G.off_rays q hq
  have pos := SimpleRay.chord_weighted_excess X off z
  have mc : Continuous (SimpleRay.model z) := (continuous_const.sub (fourier 1).continuous).div_const _
  have ec : Continuous (SimpleRay.excess X z) := (mc.add (SimpleRay.sum_continuous X z)).norm.sub mc.norm
  have ch : Continuous (fun v : Torus => chord v/2) := (continuous_const.sub (fourier 1).continuous).norm.div_const 2
  have eq (v : Torus) : rowWeight v*SimpleRay.excess X z v=SimpleRay.excess X z v-chord v/2*SimpleRay.excess X z v := by dsimp [rowWeight]; ring
  change (∫ v,rowWeight v*SimpleRay.excess X z v ∂torusHaar) ≤ _
  simp_rw [eq]; rw [integral_sub (f := SimpleRay.excess X z) (g := fun v => chord v/2*SimpleRay.excess X z v) (SimpleRay.regular ec) (SimpleRay.regular (ch.mul ec))]
  exact sub_le_self _ pos

end Littlewood.Diagrams
