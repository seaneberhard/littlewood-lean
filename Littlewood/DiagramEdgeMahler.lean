module

public import Littlewood.DiagramEdgeFibres
public import Littlewood.DiagramBisection
public import Littlewood.ChordProduct

@[expose] public section

/-! The geometric-mean comparison for wide diagrams, Proposition 4.13(a).
Disintegration includes the case of zero regularization on the auxiliary diagram. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Classical Topology
namespace Littlewood.Diagrams

/-- The Mahler measure of the signal with squared scale `T`. -/
def Diagram.regularizedMahler (G : Diagram) (T : ℝ) : ℝ :=
  geometricMean (productHaar Bool) (fun x => T+‖G.eval x‖^2)

private theorem regularized_log (a : ℝ) {t : ℝ} (ht : 0<t) :
    log (t^2+a^2)=log (t^2)+kernel a t := by
  have e : t^2+a^2=t^2*(1+(a/t)^2) := by field_simp [ht.ne']
  rw [e,log_mul (by positivity) (by positivity)]; rfl

private theorem Diagram.signal_finiteLog (G : Diagram) {T : ℝ} (hT : 0 ≤ T) :
    finiteLog (productHaar Bool) (fun x => T+‖G.eval x‖^2) := by
  rcases hT.eq_or_lt with z|t
  · subst T
    obtain ⟨nz,it,_⟩ := G.mahler_bound
    refine ⟨nz.mono fun x hx => by simpa using sq_pos_of_pos (norm_pos_iff.mpr hx),?_⟩
    simpa only [zero_add,log_pow,Nat.cast_ofNat] using it.const_mul 2
  · have ht := sqrt_pos.mpr t
    refine ⟨.of_forall fun x => by positivity,?_⟩
    conv in T+_ => rw [← sq_sqrt hT]
    simp_rw [regularized_log _ ht]
    exact (integrable_const _).add (G.integrable_logLayer ht)

theorem Diagram.regularizedMahler_zero (G : Diagram) : G.regularizedMahler 0 = G.sqMahler := by
  rw [Diagram.regularizedMahler,geometricMean,if_pos (G.signal_finiteLog (le_refl 0))]
  simp only [zero_add,log_pow,Nat.cast_ofNat,integral_const_mul,Diagram.sqMahler]

theorem Diagram.regularizedMahler_sq (G : Diagram) {t : ℝ} (ht : 0<t) :
    G.regularizedMahler (t^2)=t^2*exp (G.logLayer t) := by
  rw [Diagram.regularizedMahler,geometricMean,if_pos (G.signal_finiteLog (sq_nonneg t))]
  simp_rw [regularized_log _ ht]
  rw [integral_add (integrable_const _) (G.integrable_logLayer ht),integral_const,probReal_univ,one_smul,
    exp_add,exp_log (sq_pos_of_pos ht)]; rfl

/-- Letting the squared regularization tend to zero recovers the squared
Mahler measure, including for diagrams with zeros or a pole on the torus. -/
theorem Diagram.regularizedMahler_tendsto (G : Diagram) :
    Tendsto G.regularizedMahler (𝓝[>] (0:ℝ)) (𝓝 G.sqMahler) := by
  let f (x : UnitAddTorus Bool) := ‖G.eval x‖^2
  let F (T : ℝ) (x : UnitAddTorus Bool) := log (T+f x)
  have z := G.signal_finiteLog (le_refl 0)
  have o := G.signal_finiteLog (zero_le_one : (0:ℝ) ≤ 1)
  have pos : ∀ᵐ x ∂productHaar Bool,0<f x := by simpa only [zero_add] using z.1
  have timepos : ∀ᶠ T : ℝ in 𝓝[>] 0, 0<T := self_mem_nhdsWithin
  have times : ∀ᶠ T : ℝ in 𝓝[>] 0, 0<T ∧ T<1 :=
    timepos.and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have lim : Tendsto (fun T => ∫ x,F T x ∂productHaar Bool) (𝓝[>] (0:ℝ)) (𝓝 (∫ x,F 0 x ∂productHaar Bool)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |F 0 x|+|F 1 x|)
    · exact .of_forall fun T => (measurable_log.comp (measurable_const.add (G.eval_measurable.norm.pow_const 2))).aestronglyMeasurable
    · filter_upwards [times] with T ht
      filter_upwards [pos] with x hx
      have l : F 0 x ≤ F T x := by dsimp [F]; simpa only [zero_add] using log_le_log hx (le_add_of_nonneg_left ht.1.le)
      have h : F T x ≤ F 1 x := log_le_log (add_pos ht.1 hx) (by linarith only [ht.2])
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith only [l,h,neg_abs_le (F 0 x),le_abs_self (F 1 x),abs_nonneg (F 0 x),abs_nonneg (F 1 x)]
    · exact z.2.abs.add o.2.abs
    · filter_upwards [pos] with x hx
      have nz : (0:ℝ)+f x ≠ 0 := by rw [zero_add]; exact hx.ne'
      exact ((continuousAt_id.add continuousAt_const).log nz).tendsto.mono_left nhdsWithin_le_nhds
  have eq : (fun T => exp (∫ x,F T x ∂productHaar Bool)) =ᶠ[𝓝[>] (0:ℝ)] G.regularizedMahler := by
    filter_upwards [times] with T ht
    rw [Diagram.regularizedMahler,geometricMean,if_pos (G.signal_finiteLog ht.1.le)]
  rw [← G.regularizedMahler_zero,Diagram.regularizedMahler,geometricMean,if_pos z]
  exact (continuous_exp.continuousAt.tendsto.comp lim).congr' eq

private def fibreMean (G : Diagram) (p q r s : ℤ) (T : ℝ) (v : Torus) : ℝ :=
  exp (∫ x,log (T+‖G.eval (edgeCoords p q r s (v,x))‖^2) ∂torusHaar)

theorem Diagram.disintegrate_chart (G : Diagram) (φ : Torus × Torus → UnitAddTorus Bool)
    (mp : MeasurePreserving φ (torusHaar.prod torusHaar) (productHaar Bool)) {T : ℝ} (ht : 0 ≤ T) :
    let H (v : Torus) := exp (∫ x : Torus,log (T+‖G.eval (φ (v,x))‖^2) ∂torusHaar)
    Measurable H ∧ finiteLog torusHaar H ∧ geometricMean torusHaar H=G.regularizedMahler T ∧
      ∀ᵐ v ∂torusHaar, geometricMean torusHaar (fun x => T+‖G.eval (φ (v,x))‖^2)=H v := by
  intro H
  let f (z : UnitAddTorus Bool) := T+‖G.eval z‖^2
  let F (z : Torus×Torus) := log (f (φ z))
  have m : Measurable F := measurable_log.comp (measurable_const.add ((G.eval_measurable.comp mp.measurable).norm.pow_const 2))
  have good : finiteLog (productHaar Bool) f := G.signal_finiteLog ht
  have joint : Integrable F (torusHaar.prod torusHaar) := (mp.integrable_comp good.2.aestronglyMeasurable).mpr good.2
  have Hm : Measurable H := measurable_exp.comp m.stronglyMeasurable.integral_prod_right'.measurable
  have Hl (v : Torus) : log (H v)=∫ x,F (v,x) ∂torusHaar := log_exp _
  have Hg : finiteLog torusHaar H := ⟨.of_forall fun _ => exp_pos _,by simp_rw [Hl]; exact joint.integral_prod_left⟩
  refine ⟨Hm,Hg,?_,?_⟩
  · change geometricMean torusHaar H=geometricMean (productHaar Bool) f
    rw [geometricMean,if_pos Hg,geometricMean,if_pos good]
    simp_rw [Hl]; rw [← integral_prod F joint]
    exact congrArg exp (integral_pullback mp good.2.aestronglyMeasurable)
  · have pos := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae good.1)
    filter_upwards [joint.prod_right_ae,pos] with v it nz
    rw [geometricMean,if_pos (show finiteLog torusHaar _ from ⟨nz,it⟩)]

private theorem Diagram.disintegrate (G : Diagram) {p q r s : ℤ} (det : p*s-q*r=1) {T : ℝ} (ht : 0 ≤ T) :
    let H := fibreMean G p q r s T
    Measurable H ∧ finiteLog torusHaar H ∧ geometricMean torusHaar H=G.regularizedMahler T ∧
      ∀ᵐ v ∂torusHaar, geometricMean torusHaar (fun x => T+‖G.eval (edgeCoords p q r s (v,x))‖^2)=H v :=
  G.disintegrate_chart _ (edgeCoords_preserves det) ht

/-- Superadditivity with an integrable logarithmic upper bound. The two lower
signals may vanish on sets of positive measure. -/
theorem circle_geometricMean_add_le {f g h : Torus → ℝ} (fm : Measurable f) (gm : Measurable g)
    (fp : ∀ᵐ v ∂torusHaar,0 ≤ f v) (gp : ∀ᵐ v ∂torusHaar,0 ≤ g v)
    (hg : finiteLog torusHaar h) (bound : ∀ᵐ v ∂torusHaar,f v+g v ≤ h v) :
    geometricMean torusHaar f+geometricMean torusHaar g ≤ geometricMean torusHaar h := by
  have upper {a : Torus → ℝ} (am : Measurable a) (ap : ∀ᵐ v ∂torusHaar,0 ≤ a v)
      (le : ∀ᵐ v ∂torusHaar,a v ≤ h v) : Integrable (fun v => max (log (a v)) 0) torusHaar := by
    apply Integrable.mono' hg.2.abs (((measurable_log.comp am).max measurable_const).aestronglyMeasurable)
    filter_upwards [ap,le] with v av hv
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    rcases av.eq_or_lt with z|p
    · simp [← z]
    · exact max_le ((log_le_log p hv).trans (le_abs_self _)) (abs_nonneg _)
  have fI := upper fm fp (by filter_upwards [bound,gp] with v hv gv; linarith)
  have gI := upper gm gp (by filter_upwards [bound,fp] with v hv fv; linarith)
  apply (geometricMean_add fm gm fp gp fI gI).trans
  by_cases sg : finiteLog torusHaar (f+g)
  · rw [geometricMean,if_pos sg,geometricMean,if_pos hg]
    apply exp_le_exp.mpr (integral_mono_ae sg.2 hg.2 ?_)
    filter_upwards [bound,sg.1] with v hv pv using log_le_log pv hv
  · rw [geometricMean,if_neg sg,geometricMean,if_pos hg]; exact (exp_pos _).le

@[fun_prop] theorem Diagram.edgeFace_continuous (G : Diagram) (p q r s h : ℤ) :
    Continuous (G.edgeFace p q r s h) := by
  unfold Diagram.edgeFace; fun_prop

/-- Proposition 4.13(a), integrated in both circle variables. The four
conditions on the measurable weight only need to hold almost everywhere. -/
theorem Diagram.edge_mahler_estimate (G : Diagram) {p q r s lo hi : ℤ} (det : p*s-q*r=1)
    (hp : 0<p) (width : p<hi-lo)
    (bounds : ∀ a ∈ G.jumps, lo ≤ level p q a.1 a.2 ∧ level p q a.1 a.2 ≤ hi)
    {T S : ℝ} (ht : 0<T) (hs : 0 ≤ S) (u : Torus → ℝ) (um : Measurable u)
    (weight : ∀ᵐ v ∂torusHaar, 0 ≤ u v ∧ u v<1 ∧ 0<T-u v*S ∧
      u v*(T-u v*S+(‖G.edgeFace p q r s lo v‖+‖G.edgeFace p q r s hi v‖)^2) ≤ T-u v*S) :
    geometricMean torusHaar (fun v => twoTerm (T-u v*S) ‖G.edgeFace p q r s lo v‖ ‖G.edgeFace p q r s hi v‖)+
      geometricMean torusHaar u*(G.edgeTransfer p q lo hi).regularizedMahler S ≤ G.regularizedMahler T := by
  let aux := G.edgeTransfer p q lo hi
  let A (v : Torus) := twoTerm (T-u v*S) ‖G.edgeFace p q r s lo v‖ ‖G.edgeFace p q r s hi v‖
  let H := fibreMean G p q r s T
  let K := fibreMean aux p q r s S
  obtain ⟨_,hg,hm,hf⟩ := G.disintegrate det ht.le
  obtain ⟨km,kg,ke,kf⟩ := aux.disintegrate det hs
  have am : Measurable A := by dsimp [A,twoTerm]; fun_prop
  have ap : ∀ᵐ v ∂torusHaar,0 ≤ A v := by
    filter_upwards [weight] with v hv; have h := hv.2.2.1.le
    dsimp [A,twoTerm]; positivity
  have gp : ∀ᵐ v ∂torusHaar,0 ≤ (u*K) v := weight.mono fun v hv => mul_nonneg hv.1 (exp_pos _).le
  have bound : ∀ᵐ v ∂torusHaar,A v+(u*K) v ≤ H v := by
    filter_upwards [weight,hf,kf] with v hv h k
    have b := G.edge_fibre_estimate hp width bounds v hs hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    rwa [h,k] at b
  have result := circle_geometricMean_add_le am (um.mul km) ap gp hg bound
  rw [geometricMean_product kg,ke,hm] at result
  exact result

end Littlewood.Diagrams
