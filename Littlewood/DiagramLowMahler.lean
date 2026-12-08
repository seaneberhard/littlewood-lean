module

public import Littlewood.DiagramTail

@[expose] public section

/-! The large-Mahler case of Lemma 4.14. In fact a lower bound for the
low-scale energy depends on the Mahler measure alone. Swapping the two
torus coordinates removes the logarithmic singularity of the interval
term. Concavity supplies the comparison on (0,1]. -/
noncomputable section
open Real MeasureTheory Set
open scoped Classical
namespace Littlewood.Diagrams

private def swapCoords : UnitAddTorus Bool →+ UnitAddTorus Bool where
  toFun x i := x (!i)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem swap_preserves : MeasurePreserving swapCoords (productHaar Bool) (productHaar Bool) := by
  apply AddMonoidHom.measurePreserving
  · exact continuous_pi fun _ => continuous_apply _
  · intro x; refine ⟨swapCoords x,?_⟩; funext i; cases i <;> rfl
  · simp

private theorem interval_swap (x : UnitAddTorus Bool) : intervalModel (swapCoords x)=(intervalModel x)⁻¹ := by
  simp [intervalModel,swapCoords,inv_div]

private theorem interval_logs :
    (∀ᵐ x ∂productHaar Bool,intervalModel x ≠ 0) ∧
    Integrable (fun x => log ‖intervalModel x‖) (productHaar Bool) ∧
    (∫ x,log ‖intervalModel x‖ ∂productHaar Bool)=0 := by
  have h := (sitesDiagram ∅).mahler_bound
  simp only [Diagram.eval,sitesDiagram_sites,sitePolynomial,Finset.sum_empty,ContinuousMap.zero_apply,add_zero] at h
  refine ⟨h.1,h.2.1,?_⟩
  have eq := integral_pullback (g := fun x => log ‖intervalModel x‖) swap_preserves h.2.1.aestronglyMeasurable
  simp only [interval_swap,norm_inv,log_inv,integral_neg] at eq; linarith only [eq]

set_option maxHeartbeats 700000 in
theorem intervalLayer_reciprocal {t : ℝ} (ht : 0<t) :
    intervalLayer t+2*log t=intervalLayer t⁻¹ := by
  obtain ⟨nz,hi,mean⟩ := interval_logs
  let f (x : UnitAddTorus Bool) := kernel ‖intervalModel (swapCoords x)‖ t⁻¹
  have ii := (intervalLayer_formula (inv_pos.mpr ht)).1
  have fi : Integrable f (productHaar Bool) := (swap_preserves.integrable_comp ii.aestronglyMeasurable).mpr ii
  have fp : (∫ x,f x ∂productHaar Bool)=intervalLayer t⁻¹ :=
    integral_pullback (g := fun x => kernel ‖intervalModel x‖ t⁻¹) swap_preserves ii.aestronglyMeasurable
  have eq : (fun x => kernel ‖intervalModel x‖ t) =ᵐ[productHaar Bool] fun x => f x+2*log ‖intervalModel x‖-2*log t := by
    filter_upwards [nz] with x hx; dsimp only [f,kernel]; rw [interval_swap,norm_inv]
    let r := ‖intervalModel x‖
    have rp : 0<r := norm_pos_iff.mpr hx
    change log (1+(r/t)^2)=log (1+(r⁻¹/t⁻¹)^2)+2*log r-2*log t
    have a : 1+(r/t)^2=(r^2+t^2)/t^2 := by field_simp; ring
    have b : 1+(r⁻¹/t⁻¹)^2=(r^2+t^2)/r^2 := by field_simp
    rw [a,b,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),log_pow,log_pow]; ring
  unfold intervalLayer at fp ⊢
  rw [integral_congr_ae eq,integral_sub (f := fun x => f x+2*log ‖intervalModel x‖) (fi.fun_add (hi.const_mul 2)) (integrable_const _),
    integral_add (f := f) (g := fun x => 2*log ‖intervalModel x‖) fi (hi.const_mul 2),integral_const_mul,mean,integral_const,probReal_univ,one_smul,fp]; ring

theorem Diagram.low_mahler_bound (G : Diagram) :
    (2/3)*log G.sqMahler+(1/3)*log (G.sqMahler+1)-2/π ≤ G.low := by
  let m := G.sqMahler
  have mp : 0 < m := exp_pos _
  let F (t : ℝ) := log m+t^2*(log (m+1)-log m)-(4/π)*t
  have pt (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : F t ≤ G.layer t := by
    have tpos := ht.1
    have tsq : t^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith only [tpos])]
    have a := strictConcaveOn_log_Ioi.concaveOn.2 (x := m) (y := m+1) mp (by exact add_pos mp zero_lt_one)
      (sub_nonneg.mpr tsq) (sq_nonneg t) (show 1-t^2+t^2=1 by ring)
    simp only [smul_eq_mul] at a
    rw [show (1-t^2)*m+t^2*(m+1)=m+t^2 by ring] at a
    have floor := G.scale_floor tpos
    have hlog := log_le_log (show 0<1+m/t^2 by positivity) floor
    rw [log_exp,show 1+m/t^2=(m+t^2)/t^2 by field_simp <;> ring,log_div (by positivity) (by positivity),log_pow] at hlog
    have top := intervalLayer_le (inv_pos.mpr tpos)
    rw [div_inv_eq_mul,← intervalLayer_reciprocal tpos] at top
    change _ ≤ ∫ x,kernel ‖G.eval x‖ t-kernel ‖intervalModel x‖ t ∂productHaar Bool
    rw [integral_sub (G.integrable_logLayer tpos) (intervalLayer_formula tpos).1]
    change F t ≤ G.logLayer t-intervalLayer t
    calc
      F t = ((1-t^2)*log m+t^2*log (m+1))-(4/π)*t := by dsimp only [F]; ring
      _ ≤ log (m+t^2)-(4/π)*t := sub_le_sub_right a _
      _ ≤ G.logLayer t-intervalLayer t := by
        norm_num only [Nat.cast_ofNat] at hlog
        linarith only [hlog,top]
  have c : Continuous F := by dsimp [F]; fun_prop
  have i : IntegrableOn G.layer (Ioi 0) := G.layer_energy.1.integral_prod_right
  have h := setIntegral_mono_on (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (i.mono_set (fun _ hx => hx.1)) measurableSet_Ioc pt
  change (∫ t in Ioc (0:ℝ) 1,F t) ≤ G.low at h
  rw [← intervalIntegral.integral_of_le zero_le_one] at h
  dsimp only [F] at h
  have ti : IntervalIntegrable (fun t : ℝ => t^2*(log (m+1)-log m)) volume 0 1 :=
    ((continuous_id.pow 2).mul continuous_const).intervalIntegrable ..
  have li : IntervalIntegrable (fun t : ℝ => (4/π)*t) volume 0 1 := (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_sub (f := fun t => log m+t^2*(log (m+1)-log m)) (intervalIntegrable_const.add ti) li,
    intervalIntegral.integral_add intervalIntegrable_const ti,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,integral_pow,integral_id] at h
  norm_num [smul_eq_mul] at h
  change (2/3)*log m+(1/3)*log (m+1)-2/π ≤ _
  calc
    _ = (log m+1/3*(log (m+1)-log m))-(4/π)*(1/2) := by ring
    _ ≤ G.low := sub_le_iff_le_add.mpr h

/-- The first branch of Lemma 4.14, with its explicit margin. -/
theorem Diagram.low_of_large_mahler (G : Diagram) (hm : 1.8 ≤ G.sqMahler) :
    1/14+0.0075 < G.low := by
  have a := log_le_log (by norm_num : (0:ℝ)<1.8) hm
  have b := log_le_log (by norm_num : (0:ℝ)<2.8) (show 2.8 ≤ G.sqMahler+1 by linarith only [hm])
  linarith only [low_scale_margins.1,G.low_mahler_bound,a,b]

/-- The unconditional compact-band floor in Lemma 4.15. -/
theorem Diagram.band_floor (G : Diagram) : 1+G.sqMahler*exp 2/16 ≤ exp G.band := by
  have a := G.band_envelope (by norm_num : (2:ℝ) ≤ 2)
  have b := G.scale_floor (by norm_num : (0:ℝ)<2)
  linarith only [a,b]

theorem Diagram.band_of_large_mahler (G : Diagram) (large : 3.1 ≤ G.sqMahler) : 2.408 ≤ exp G.band := by
  have ec : exp 2=exp 1*exp 1 := by rw [← exp_add]; norm_num
  have e : (7.3:ℝ) ≤ exp 2 := by rw [ec]; nlinarith only [exp_one_gt_d9,sq_nonneg (exp 1-2.7182818283)]
  have prod := mul_le_mul large e (by norm_num : (0:ℝ) ≤ 7.3) (by linarith only [large] : 0 ≤ G.sqMahler)
  linarith only [G.band_floor,prod]

/-- The remaining analytic statements needed for the uniform part of
Proposition 4.9. Each new statement is an explicit hypothesis. -/
theorem uniform_gap_of_remaining_estimates (simple : SimpleRayBounds)
    (low : ∃ c : ℝ,0<c ∧ ∀ G : Diagram,G.Wide → G.sqMahler<1.8 → 1/14+c ≤ G.low)
    (band : ∀ G : Diagram,G.Wide → G.sqMahler<3.1 →
      2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler)) :
    ∃ c : ℝ,0<c ∧ ∀ G : Diagram,¬G.IsInterval → c ≤ G.energy := by
  obtain ⟨c,pos,hlo⟩ := low
  apply uniform_diagram_gap simple _ (wideBisection_of_band fun G h => (G.band_margin_of_thresholds (by
    by_cases large : 3.1 ≤ G.sqMahler
    · exact Or.inl (G.band_of_large_mahler large)
    · exact band G h (lt_of_not_ge large))).le)
  refine ⟨min c 0.0075,lt_min pos (by norm_num),?_⟩
  intro G h; by_cases large : 1.8 ≤ G.sqMahler
  · exact (add_le_add_right (min_le_right ..) _).trans (G.low_of_large_mahler large).le
  · exact (add_le_add_right (min_le_left ..) _).trans (hlo G h (lt_of_not_ge large))

theorem exact_gap_of_remaining_estimates (gr : PrimeGreenRuzsa) (simple : SimpleRayBounds)
    (low : ∃ c : ℝ,0<c ∧ ∀ G : Diagram,G.Wide → G.sqMahler<1.8 → 1/14+c ≤ G.low)
    (band : ∀ G : Diagram,G.Wide → G.sqMahler<3.1 →
      2.408 ≤ exp G.band ∨ (2.395 ≤ exp G.band ∧ 1.8 ≤ G.sqMahler)) : ExactGap := by
  obtain ⟨c,pos,gap⟩ := uniform_gap_of_remaining_estimates simple low band
  exact exact_gap_of_diagram_positivity gr fun G h => pos.trans_le (gap G h)

end Littlewood.Diagrams
