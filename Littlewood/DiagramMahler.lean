module

public import Littlewood.DiagramEnergy
public import Littlewood.MultivariateMahler

@[expose] public section

/-! The Mahler bound for the actual rational function of a diagram (Lemma 4.10).
Clear all negative powers with one monomial. Setting z=1 leaves a monomial
times 1-w, so the resulting integer polynomial is nonzero. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
open scoped Classical
namespace Littlewood.Diagrams

private def pairCoords : UnitAddTorus Bool →+ (Fin 2 → Torus) where
  toFun x := ![x false, x true]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl

private theorem pair_preserving :
    MeasurePreserving pairCoords (productHaar Bool) (productHaar (Fin 2)) := by
  apply AddMonoidHom.measurePreserving
  · apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _
  · intro y; refine ⟨fun i => if i then y 1 else y 0, ?_⟩
    ext i; fin_cases i <;> rfl
  · simp

private def siteSign (p : ℤ × ℤ) : ℤ := if insideCore p.1 p.2 then -1 else 1

private def cleared (X : Finset (ℤ × ℤ)) (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  let z := MvPolynomial.X (R := ℤ) (0 : Fin 2)
  let w := MvPolynomial.X (R := ℤ) (1 : Fin 2)
  z^n*w^n*(1-w) + (1-z) * ∑ p ∈ X, MvPolynomial.C (siteSign p) *
    z^((n:ℤ)+p.1).toNat*w^((n:ℤ)+p.2).toNat

private theorem cleared_ne_zero (X : Finset (ℤ × ℤ)) (n : ℕ) : cleared X n ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.eval ![(1:ℤ),2]) h
  simp [cleared] at e

private theorem cleared_norm (G : Diagram) (n : ℕ)
    (hn : ∀ p ∈ G.sites,0 ≤ (n:ℤ)+p.1 ∧ 0 ≤ (n:ℤ)+p.2)
    (x : UnitAddTorus Bool) (hp : 1-fourier 1 (x false) ≠ 0) :
    ‖circleEval (MvPolynomial.map (Int.castRingHom ℂ) (cleared G.sites n)) (pairCoords x)‖ =
      ‖1-fourier 1 (x false)‖ * ‖G.eval x‖ := by
  let z := fourier 1 (x false)
  let w := fourier 1 (x true)
  let mon (p : ℤ × ℤ) := (siteSign p : ℂ)*fourier p.1 (x false)*fourier p.2 (x true)
  have sp : sitePolynomial G.sites x = ∑ p ∈ G.sites,mon p := by
    simp only [sitePolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply sum_congr rfl; intro p _
    simp [mon,siteSign,mFourier,exponent,Fintype.prod_bool,mul_comm,mul_left_comm,mul_assoc]
  have shift (k : ℤ) (y : Torus) (hk : 0 ≤ (n:ℤ)+k) :
      fourier 1 y^((n:ℤ)+k).toNat = fourier 1 y^n * fourier k y := by
    rw [← character_nat,Int.toNat_of_nonneg hk,fourier_add,character_nat]
  let P := cleared G.sites n
  have e : circleEval (MvPolynomial.map (Int.castRingHom ℂ) P) (pairCoords x) =
      (z^n*w^n)*((1-z)*G.eval x) := by
    simp only [P,cleared,circleEval,map_add,map_mul,map_sub,map_pow,map_one,map_sum,
      MvPolynomial.map_X,MvPolynomial.map_C,MvPolynomial.eval_X,MvPolynomial.eval_C,
      Int.coe_castRingHom,Diagram.eval,intervalModel,sp]
    change z^n*w^n*(1-w)+(1-z)*(∑ p ∈ G.sites,
      (siteSign p:ℂ)*z^((n:ℤ)+p.1).toNat*w^((n:ℤ)+p.2).toNat) =
      (z^n*w^n)*((1-z)*((1-w)/(1-z)+∑ p ∈ G.sites,mon p))
    have hs : (∑ p ∈ G.sites,(siteSign p:ℂ)*z^((n:ℤ)+p.1).toNat*w^((n:ℤ)+p.2).toNat) =
        (z^n*w^n)* ∑ p ∈ G.sites,mon p := by
      rw [mul_sum]; apply sum_congr rfl; intro p h
      rw [shift p.1 _ (hn _ h).1,shift p.2 _ (hn _ h).2]
      dsimp [mon,z,w]; ring
    rw [hs]; change 1-z ≠ 0 at hp; field_simp; ring
  rw [e,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_character,norm_character]
  simp [z,w]

private theorem transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} {f : X → Y} (m : MeasurePreserving f μ ν)
      {g : Y → ℝ} (hi : Integrable g ν) : (∫ x,g (f x) ∂μ)=∫ y,g y ∂ν := by
    have E := integral_map m.measurable.aemeasurable (f := g) (by rw [m.map_eq]; exact hi.aestronglyMeasurable)
    rw [m.map_eq] at E; exact E.symm

/-- The logarithm is integrable, the diagram is nonzero almost everywhere,
and its Mahler measure is at least one. -/
theorem Diagram.mahler_bound (G : Diagram) :
    (∀ᵐ x ∂productHaar Bool,G.eval x ≠ 0) ∧
    Integrable (fun x => log ‖G.eval x‖) (productHaar Bool) ∧
    0 ≤ ∫ x,log ‖G.eval x‖ ∂productHaar Bool := by
  let n := ∑ p ∈ G.sites, (p.1.natAbs+p.2.natAbs)
  have hn (p : ℤ × ℤ) (h : p ∈ G.sites) : 0 ≤ (n:ℤ)+p.1 ∧ 0 ≤ (n:ℤ)+p.2 := by
    have le : p.1.natAbs+p.2.natAbs ≤ n := single_le_sum (f := fun q : ℤ × ℤ => q.1.natAbs+q.2.natAbs)
      (fun _ _ => Nat.zero_le _) h
    omega
  let P := MvPolynomial.map (Int.castRingHom ℂ) (cleared G.sites n)
  have pn : P ≠ 0 := by
    rw [← (MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℂ)).map_zero]
    exact (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective).ne (cleared_ne_zero G.sites n)
  have pc (m) : P.coeff m ≠ 0 → 1 ≤ ‖P.coeff m‖ := by
    dsimp only [P]; rw [MvPolynomial.coeff_map]
    generalize (cleared G.sites n).coeff m = k
    change (k:ℂ) ≠ 0 → 1 ≤ ‖(k:ℂ)‖
    intro h; have hk : k ≠ 0 := by exact_mod_cast h
    rw [Complex.norm_intCast,← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  obtain ⟨nz,li,mean⟩ := multivariate_log_mean P pn pc
  let pr : UnitAddTorus Bool →+ Torus := Pi.evalAddMonoidHom _ false
  have mp : MeasurePreserving pr (productHaar Bool) torusHaar :=
    AddMonoidHom.measurePreserving (continuous_apply false) (fun t => ⟨fun _ => t,rfl⟩) (by simp)
  obtain ⟨cd,cm⟩ := log_chord_integrable_mean
  have pl := mp.quasiMeasurePreserving.ae nonzero_character_ae
  have nl := pair_preserving.quasiMeasurePreserving.ae nz
  have good : ∀ᵐ x ∂productHaar Bool,G.eval x ≠ 0 := by
    filter_upwards [pl,nl] with x hx h
    exact fun h0 => h (norm_eq_zero.mp (by simpa [h0] using cleared_norm G n hn x hx))
  have eq : (fun x => log ‖G.eval x‖) =ᵐ[productHaar Bool] fun x =>
      log ‖circleEval P (pairCoords x)‖-log ‖1-fourier 1 (pr x)‖ := by
    filter_upwards [pl,good] with x hx hg
    change 1-fourier 1 (x false) ≠ 0 at hx
    rw [cleared_norm G n hn x hx,log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hg)]
    change _ = _ - log ‖1-fourier 1 (x false)‖; ring
  have fi := (pair_preserving.integrable_comp li.aestronglyMeasurable).mpr li
  have di := (mp.integrable_comp cd.aestronglyMeasurable).mpr cd
  change Integrable (fun x => log ‖circleEval P (pairCoords x)‖) _ at fi
  change Integrable (fun x => log ‖1-fourier 1 (pr x)‖) _ at di
  refine ⟨good,(fi.sub di).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub fi di]
  rw [transfer (g := fun y => log ‖circleEval P y‖) pair_preserving li,transfer (g := fun y => log ‖1-fourier 1 y‖) mp cd,cm,sub_zero]; exact mean

end Littlewood.Diagrams
