module

public import Littlewood.DiagramEnergy
public import Littlewood.BoundaryRoot

@[expose] public section

/-! The even and odd diagrams give the two algebraic summands in Lemma 4.15.
The evaluation formula excludes both square roots of one. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped Classical
namespace Littlewood.Diagrams

def doubleFirst (x : UnitAddTorus Bool) : UnitAddTorus Bool :=
  fun b => if b then x true else (2:ℤ) • x false

theorem doubleFirst_preserving :
    MeasurePreserving doubleFirst (productHaar Bool) (productHaar Bool) := by
  let f (i : Bool) (t : Torus) := if i then t else (2:ℤ) • t
  have mp (i) : MeasurePreserving (f i) torusHaar torusHaar := by
    cases i
    · exact Measure.measurePreserving_zsmul torusHaar (by decide : (2:ℤ) ≠ 0)
    · exact MeasurePreserving.id _
  have eq : doubleFirst = fun x i => f i (x i) := by funext x b; cases b <;> rfl
  rw [eq]; exact measurePreserving_pi _ _ mp

def halfShift : UnitAddTorus Bool := fun b => if b then 0 else ((1/2:ℝ):Torus)

theorem shift_character (x : UnitAddTorus Bool) :
    fourier 1 ((x+halfShift) false) = -fourier 1 (x false) := by
  have half : fourier 1 ((1/2:ℝ):Torus) = -1 := by
    rw [fourier_coe_apply,← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  change fourier 1 (x false+((1/2:ℝ):Torus))=_
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul] at half ⊢
  rw [half,mul_neg_one]

theorem double_shift (x : UnitAddTorus Bool) : doubleFirst (x+halfShift)=doubleFirst x := by
  ext b; cases b
  · change (2:ℤ) • (x false+((1/2:ℝ):Torus)) = _
    rw [zsmul_add,← AddCircle.coe_zsmul,zsmul_eq_mul]
    norm_num [doubleFirst,AddCircle.coe_period (1:ℝ)]
  · simp [doubleFirst,halfShift]

theorem Diagram.sites_part_iff (G : Diagram) {i : ℤ} (hi : i=0 ∨ i=1) (k m : ℤ) :
    (k,m) ∈ (G.part i).sites ↔ (2*k+i,m) ∈ G.sites := by
  have sign : 0 ≤ 2*k+i ↔ 0 ≤ k := by omega
  rw [Diagram.mem_sites,Diagram.mem_sites]
  simp only [Ray.mem_defects,Diagram.part,Ray.part,sign]
  split
  · rfl
  split
  · rfl
  exact mem_extra_part_iff G i k m

private def liftSite (i : ℤ) (p : ℤ × ℤ) := (2*p.1+i,p.2)

private theorem sites_image (G : Diagram) {i : ℤ} (hi : i=0 ∨ i=1) :
    (G.part i).sites.image (liftSite i) = G.sites.filter (fun p => p.1 % 2 = i) := by
  ext ⟨k,m⟩; rw [mem_image,mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨(G.sites_part_iff hi a b).mp hab, by dsimp [liftSite]; omega⟩
  · rintro ⟨hm,par⟩
    have eq : 2*(k/2)+i=k := by omega
    exact ⟨(k/2,m),(G.sites_part_iff hi _ _).mpr (eq.symm ▸ hm : (2*(k/2)+i,m) ∈ G.sites),
      Prod.ext eq rfl⟩

private def term (p : ℤ × ℤ) (x : UnitAddTorus Bool) : ℂ :=
  (if insideCore p.1 p.2 then -1 else 1)*fourier p.1 (x false)*fourier p.2 (x true)

private theorem polynomial_formula (X : Finset (ℤ × ℤ)) (x : UnitAddTorus Bool) :
    sitePolynomial X x=∑ p ∈ X,term p x := by
  simp only [sitePolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl; rintro ⟨k,m⟩ _
  simp [term,mFourier,Fintype.prod_bool,exponent,mul_comm,mul_left_comm,mul_assoc]

theorem Diagram.polynomial_bisection (G : Diagram) (x : UnitAddTorus Bool) :
    sitePolynomial G.sites x = sitePolynomial (G.part 0).sites (doubleFirst x)
      + fourier 1 (x false)*sitePolynomial (G.part 1).sites (doubleFirst x) := by
  have split (i : ℤ) (hi : i=0 ∨ i=1) :
      (∑ p ∈ G.sites.filter (fun p => p.1%2=i),term p x) =
      fourier i (x false)*sitePolynomial (G.part i).sites (doubleFirst x) := by
    rw [← sites_image G hi,sum_image,polynomial_formula,mul_sum]
    · apply sum_congr rfl; rintro ⟨k,m⟩ _
      have core : insideCore (2*k+i) m ↔ insideCore k m := by unfold insideCore; omega
      have twice : fourier (2*k) (x false)=fourier k ((2:ℤ) • x false) := by
        simp only [fourier_apply,smul_smul]; rw [mul_comm]
      simp only [term,liftSite,core,fourier_add,twice,doubleFirst,Bool.false_eq_true,if_false,if_true]
      ring
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
      have hk := congrArg Prod.fst eq
      have hm := congrArg Prod.snd eq
      apply Prod.ext <;> dsimp [liftSite] at * <;> omega
  have partition := sum_filter_add_sum_filter_not G.sites (fun p => p.1%2=0) (fun p => term p x)
  have odd : G.sites.filter (fun p => ¬p.1%2=0) = G.sites.filter (fun p => p.1%2=1) := by
    apply filter_congr; intro p _; omega
  rw [odd,split 0 (Or.inl rfl),split 1 (Or.inr rfl)] at partition
  simpa [polynomial_formula,fourier_zero] using partition.symm

/-- The actual parity decomposition of the two-torus rational function. -/
theorem Diagram.eval_bisection (G : Diagram) (x : UnitAddTorus Bool)
    (regular : 1-fourier 1 ((doubleFirst x) false) ≠ 0) :
    G.eval x=(G.part 0).eval (doubleFirst x)+fourier 1 (x false)*(G.part 1).eval (doubleFirst x) := by
  let z := fourier 1 (x false)
  let w := fourier 1 (x true)
  have sq : fourier 1 ((doubleFirst x) false)=z^2 := by
    change fourier 1 ((2:ℤ) • x false)=_
    rw [show fourier 1 ((2:ℤ) • x false)=fourier (2:ℤ) (x false) by simp [fourier_apply]]
    exact character_nat 2 _
  rw [sq] at regular
  have hz : 1-z ≠ 0 := fun e => regular (by rw [← sub_eq_zero.mp e]; norm_num)
  simp only [Diagram.eval,G.polynomial_bisection,intervalModel,sq]
  change (1-w)/(1-z)+_ = ((1-w)/(1-z^2)+_)+z*((1-w)/(1-z^2)+_)
  change (1-w)/(1-z)+(sitePolynomial _ _+z*sitePolynomial _ _) = _
  field_simp; ring

theorem doubleFirst_regular :
    ∀ᵐ x ∂productHaar Bool,1-fourier 1 ((doubleFirst x) false) ≠ 0 := by
  let pr : UnitAddTorus Bool →+ Torus := Pi.evalAddMonoidHom _ false
  have mp : MeasurePreserving pr (productHaar Bool) torusHaar :=
    AddMonoidHom.measurePreserving (continuous_apply false) (fun t => ⟨fun _ => t,rfl⟩) (by simp)
  exact doubleFirst_preserving.quasiMeasurePreserving.ae (mp.quasiMeasurePreserving.ae nonzero_character_ae)

end Littlewood.Diagrams
