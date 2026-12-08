module

public import Littlewood.DiagramBisection
public import Littlewood.MahlerAlgebra
public import Littlewood.BisectionRemainder

@[expose] public section

/-! The scale comparison in Lemma 4.15 and the positive quartic tail
correction. The uniform time average is taken on the unit-length interval
(1,2]. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Littlewood.Diagrams

private def timeMeasure : Measure ℝ := volume.restrict (Ioc 1 2)
private instance : IsProbabilityMeasure timeMeasure := ⟨by norm_num [timeMeasure,Real.volume_Ioc]⟩

def Diagram.band (G : Diagram) : ℝ := ∫ t in Ioc (1:ℝ) 2,G.logLayer t

private theorem mean_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (fm : Measurable f) (gm : Measurable g)
    (fp : finiteLog μ f) (gp : finiteLog μ g) (sp : finiteLog μ (f+g)) :
    exp (∫ x,log (f x) ∂μ)+exp (∫ x,log (g x) ∂μ) ≤ exp (∫ x,log (f x+g x) ∂μ) := by
  have h := geometricMean_add fm gm (fp.1.mono fun _ h => h.le) (gp.1.mono fun _ h => h.le)
    fp.2.pos_part gp.2.pos_part
  simpa only [geometricMean,if_pos fp,if_pos gp,if_pos sp,Pi.add_apply] using h

private theorem Diagram.square_scale_mean (G : Diagram) {a : ℝ} (ha : 0<a) :
    finiteLog (productHaar Bool) (fun x => a*‖G.eval x‖^2) ∧
    exp (∫ x,log (a*‖G.eval x‖^2) ∂productHaar Bool)=a*G.sqMahler := by
  obtain ⟨nz,li,_⟩ := G.mahler_bound
  have eq : (fun x => log (a*‖G.eval x‖^2)) =ᵐ[productHaar Bool] fun x => log a+2*log ‖G.eval x‖ := by
    filter_upwards [nz] with x hx
    rw [log_mul ha.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),log_pow]; norm_num
  refine ⟨⟨nz.mono (fun x hx => mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))),
    ((integrable_const _).add (li.const_mul 2)).congr eq.symm⟩,?_⟩
  rw [integral_congr_ae eq,integral_add (integrable_const _) (li.const_mul 2),integral_const_mul,
    integral_const,probReal_univ,one_smul,exp_add,exp_log ha]; rfl

private def signal (G : Diagram) (t : ℝ) (x : UnitAddTorus Bool) := 1+(‖G.eval x‖/t)^2

private theorem signal_good (G : Diagram) {t : ℝ} (ht : 0<t) :
    finiteLog (productHaar Bool) (signal G t) :=
  ⟨.of_forall fun x => by unfold signal; positivity,G.integrable_logLayer ht⟩

theorem Diagram.scale_floor (G : Diagram) {t : ℝ} (ht : 0<t) :
    1+G.sqMahler/t^2 ≤ exp (G.logLayer t) := by
  let μ := productHaar Bool
  let a := (t^2)⁻¹
  obtain ⟨good,mean⟩ := G.square_scale_mean (a := a) (by dsimp [a]; positivity)
  have sum : (fun _ : UnitAddTorus Bool => (1:ℝ))+(fun x => a*‖G.eval x‖^2)=signal G t := by
    funext x; dsimp only [signal,a,Pi.add_apply]; ring
  have h := mean_sum (μ := μ) (f := fun _ => 1) measurable_const (g := fun x => a*‖G.eval x‖^2)
    (by fun_prop) ⟨.of_forall fun _ => zero_lt_one,by simp⟩ good (sum ▸ signal_good G ht)
  rw [mean] at h
  simp only [log_one,integral_zero,exp_zero] at h
  have rhs : (∫ x,log (1+a*‖G.eval x‖^2) ∂μ)=G.logLayer t := integral_congr_ae (.of_forall fun x => congrArg log (congrFun sum x))
  rw [rhs] at h; simpa [a,div_eq_inv_mul] using h

/-- Separating the square signal at two scales before applying
superadditivity of the geometric mean. -/
theorem Diagram.scale_compare (G : Diagram) {s t : ℝ} (hs : 0<s) (hst : s ≤ t) :
    exp (G.logLayer t) + ((s^2)⁻¹-(t^2)⁻¹)*G.sqMahler ≤ exp (G.logLayer s) := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  let a := (s^2)⁻¹-(t^2)⁻¹
  have ht := hs.trans hlt
  have ha : 0<a := sub_pos.mpr (inv_lt_inv₀ (sq_pos_of_pos ht) (sq_pos_of_pos hs) |>.mpr (sq_lt_sq' (by linarith) hlt))
  obtain ⟨good,mean⟩ := G.square_scale_mean ha
  have sum : signal G t+(fun x => a*‖G.eval x‖^2)=signal G s := by
    funext x; dsimp only [signal,a,Pi.add_apply]; ring
  have h := mean_sum (f := signal G t) (g := fun x => a*‖G.eval x‖^2)
    (by unfold signal; fun_prop) (by fun_prop) (signal_good G ht) good (sum ▸ signal_good G hs)
  rw [mean] at h
  exact h.trans_eq (congrArg exp (integral_congr_ae (.of_forall fun x => congrArg log (congrFun sum x))))

theorem Diagram.logLayer_measurable (G : Diagram) : Measurable G.logLayer := by
  have m : Measurable (fun p : ℝ × UnitAddTorus Bool => kernel ‖G.eval p.2‖ p.1) := by unfold kernel; fun_prop
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem Diagram.logLayer_le (G : Diagram) {s t : ℝ} (hs : 0<s) (hst : s ≤ t) :
    G.logLayer t ≤ G.logLayer s := by
  apply integral_mono (G.integrable_logLayer (hs.trans_le hst)) (G.integrable_logLayer hs)
  intro x; unfold kernel
  apply log_le_log (by positivity); apply add_le_add_right
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hs.le.trans hst)) (div_le_div_of_nonneg_left (norm_nonneg _) hs hst) 2

private theorem Diagram.band_integrable (G : Diagram) : Integrable G.logLayer timeMeasure := by
  apply Integrable.mono' (integrable_const (G.logLayer 1)) G.logLayer_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1:ℝ) 2) measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G.logLayer t from integral_nonneg fun x => kernel_nonneg ‖G.eval x‖ t)]
  exact G.logLayer_le zero_lt_one ht.1.le

private theorem time_inverse_square {a : ℝ} (ha : 0<a) :
    finiteLog timeMeasure (fun t => a/t^2) ∧
    exp (∫ t,log (a/t^2) ∂timeMeasure)=a*exp 2/16 := by
  have mem := ae_restrict_mem (μ := volume) (s := Ioc (1:ℝ) 2) measurableSet_Ioc
  have timepos : ∀ᵐ t ∂timeMeasure,0<t := mem.mono fun _ h => zero_lt_one.trans h.1
  have li : Integrable log timeMeasure := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 2)).1
  have eq : (fun t : ℝ => log (a/t^2)) =ᵐ[timeMeasure] fun t => log a-2*log t := by
    filter_upwards [timepos] with t ht
    rw [log_div ha.ne' (pow_ne_zero _ ht.ne'),log_pow]; norm_num
  refine ⟨⟨timepos.mono (fun t ht => div_pos ha (sq_pos_of_pos ht)),((integrable_const _).sub (li.const_mul 2)).congr eq.symm⟩,?_⟩
  have moment : (∫ t,log t ∂timeMeasure)=2*log 2-1 := by
    rw [timeMeasure,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),integral_log]; simp; ring
  rw [integral_congr_ae eq,integral_sub (integrable_const _) (li.const_mul 2),integral_const,probReal_univ,
    one_smul,integral_const_mul,moment]
  rw [show log a-2*(2*log 2-1)=log a+2-4*log 2 by ring,exp_sub,exp_add,exp_log ha,
    show 4*log 2=log ((2:ℝ)^4) by rw [log_pow]; norm_num,exp_log (by norm_num)]; norm_num

/-- The upper envelope used in the tail integral, with its exact
coefficient exp(2)/16 coming from the geometric mean in time. -/
theorem Diagram.band_envelope (G : Diagram) {t : ℝ} (ht : 2 ≤ t) :
    exp (G.logLayer t)-G.sqMahler/t^2+G.sqMahler*exp 2/16 ≤ exp G.band := by
  let A := exp (G.logLayer t)-G.sqMahler/t^2
  have floor := G.scale_floor (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ht)
  have ap : 0<A := by dsimp [A]; linarith only [floor]
  have mpos : 0<G.sqMahler := exp_pos _
  obtain ⟨good,mean⟩ := time_inverse_square mpos
  let H (s : ℝ) := A+G.sqMahler/s^2
  have mem := ae_restrict_mem (μ := volume) (s := Ioc (1:ℝ) 2) measurableSet_Ioc
  have hpos (s : ℝ) : 0<H s := by dsimp [H]; positivity
  have cmp : ∀ᵐ s ∂timeMeasure,log (H s) ≤ G.logLayer s := by
    filter_upwards [mem] with s hs
    have b := G.scale_compare (zero_lt_one.trans hs.1) (hs.2.trans ht)
    apply (log_le_iff_le_exp (hpos s)).mpr
    convert b using 1; dsimp [H,A]; ring
  have hli : Integrable (fun s => log (H s)) timeMeasure := by
    apply integrable_of_le_of_le (by apply Measurable.aestronglyMeasurable; dsimp [H]; fun_prop)
      (g₁ := fun _ => log A) (g₂ := G.logLayer) _ cmp (integrable_const _) G.band_integrable
    exact .of_forall fun s => log_le_log ap (le_add_of_nonneg_right (by positivity))
  have h := mean_sum (μ := timeMeasure) (f := fun _ => A) (g := fun s => G.sqMahler/s^2)
    measurable_const (by fun_prop) ⟨.of_forall fun _ => ap,integrable_const _⟩ good
    ⟨.of_forall hpos,hli⟩
  rw [integral_const,probReal_univ,one_smul,exp_log ap,mean] at h
  exact h.trans (exp_le_exp.mpr (integral_mono_ae hli G.band_integrable cmp))

end Littlewood.Diagrams
