module

public import Littlewood.DirichletLower
public import Littlewood.StrongReduction

@[expose] public section

/-! The single-progression case of Lemma 2.25 with its sharp coefficient
and an explicit uniform additive loss. -/
noncomputable section
open MeasureTheory Real Set
namespace Littlewood

theorem even_window_arc (f : Torus → ℝ) (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (heven : ∀ x, f (-x)=f x) (j : ℕ) {R t : ℝ} (hR : 0 ≤ R) (hhalf : R ≤ 1/2)
    (hband : (j:ℝ)*R ≤ 1/(2*t)) :
    2*(∫ x in (0:ℝ)..R, f (x:Torus)) ≤ ∫ x in frequencyWindow j t, f x ∂torusHaar := by
  let W := frequencyWindow j t
  have hmW : MeasurableSet W := measurableSet_le (continuous_id.nsmul j).norm.measurable measurable_const
  let F (x : ℝ) := f (x:Torus)
  let G (x : ℝ) := W.indicator f (x:Torus)
  have hc : Continuous F := hf.comp (AddCircle.continuous_mk' (1:ℝ))
  have even : (∫ x in -R..0, F x) = ∫ x in (0:ℝ)..R, F x := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := R) F
    simpa only [F,neg_zero,AddCircle.coe_neg,heven] using h.symm
  have eq (x : ℝ) (hx : x ∈ Ioc (-R) R) : G x = F x := by
    have hn : ‖(x:Torus)‖ ≤ R := (show ‖(x:Torus)‖ ≤ |x| from QuotientAddGroup.norm_mk_le_norm).trans (abs_le.mpr ⟨hx.1.le,hx.2⟩)
    apply indicator_of_mem
    exact (show ‖j • (x:Torus)‖ ≤ (j:ℝ)*‖(x:Torus)‖ from norm_nsmul_le).trans ((mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans hband)
  have hgi : IntegrableOn G (Ioc (-1/2) (1/2)) := by
    let U := (fun x : ℝ => (x:Torus)) ⁻¹' W
    have hU : MeasurableSet U := (AddCircle.continuous_mk' (1:ℝ)).measurable hmW
    have h : G=U.indicator F := by ext x; by_cases hx : (x:Torus) ∈ W <;> simp [G,U,F,hx]
    rw [h]; exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator hU
  have hreal : (∫ x in W, f x ∂torusHaar) = ∫ x in Ioc (-1/2) (1/2), G x := by
    have hm : (volume : Measure Torus) = torusHaar := by simpa [torusHaar] using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
    rw [← integral_indicator hmW,← hm,← AddCircle.integral_preimage (1:ℝ) (-1/2),show (-1/2:ℝ)+1=1/2 by norm_num]
  change 2*(∫ x in (0:ℝ)..R, F x) ≤ _
  calc
    _ = ∫ x in -R..R, F x := by rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R),even]; ring
    _ = ∫ x in Ioc (-R) R, G x := by rw [intervalIntegral.integral_of_le (by linarith)]; exact setIntegral_congr_fun measurableSet_Ioc fun x hx => (eq x hx).symm
    _ ≤ ∫ x in Ioc (-1/2) (1/2), G x := setIntegral_mono_set hgi (ae_of_all _ (fun x => Set.indicator_nonneg (fun x _ => hnn x) _))
      (ae_of_all _ (Ioc_subset_Ioc (by linarith) hhalf))
    _ = _ := hreal.symm

theorem norm_progression_dirichlet (p : AP) (x : Torus) :
    ‖positiveSum p.points x‖ = dirichletMass p.length (p.step • x) := by
  rw [progression_geom_sum,norm_mul,norm_character,one_mul]
  simp only [dirichletMass,fourier_apply,one_zsmul,natCast_zsmul]

/-- For a progression of step d dividing q, the loss is precisely
bounded by (4/π²) log(2K) when q/d ≤ K. -/
theorem single_progression_window (p : AP) {q : ℕ} {t K : ℝ} (hq : 0 < q) (hd : p.step ∣ q)
    (hK : 1 ≤ K) (ht : 1 ≤ t) (hkq : (q:ℝ) ≤ K*p.step) :
    sharpConstant*max 0 (log ((p.length:ℝ)/t))-sharpConstant*log (2*K) ≤
      ∫ x in frequencyWindow q t, ‖positiveSum p.points x‖ ∂torusHaar := by
  have hpK := zero_lt_one.trans_le hK
  have hpt := zero_lt_one.trans_le ht
  have hc := sharpConstant_pos
  have hlogK : 0 ≤ log (2*K) := log_nonneg (by linarith)
  by_cases hsmall : (p.length:ℝ) ≤ t
  · rw [max_eq_left (log_nonpos (div_nonneg (Nat.cast_nonneg _) hpt.le) ((div_le_one hpt).mpr hsmall)),mul_zero]
    exact (by linarith [mul_nonneg hc.le hlogK] : 0-sharpConstant*log (2*K) ≤ 0).trans (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨j,rfl⟩ := hd
  have hdp : (0:ℝ) < p.step := by exact_mod_cast p.step_pos
  have hjK : (j:ℝ) ≤ K := by rw [Nat.cast_mul,mul_comm K] at hkq; exact le_of_mul_le_mul_left hkq hdp
  let R := 1/(2*K*t)
  have hR : 0 < R := by dsimp [R]; positivity
  have hhalf : R ≤ 1/2 := by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; nlinarith [mul_le_mul hK ht zero_le_one hpK.le]
  have hband : (j:ℝ)*R ≤ 1/(2*t) := by
    apply (mul_le_mul_of_nonneg_right hjK hR.le).trans_eq
    dsimp [R]; field_simp; ring
  let W := frequencyWindow j t
  let d (x : Torus) := p.step • x
  have hW : MeasurableSet W := measurableSet_le (continuous_id.nsmul j).norm.measurable measurable_const
  have hmap : Measure.map d torusHaar = torusHaar := by
    have h := Measure.measurePreserving_zsmul torusHaar (show (p.step:ℤ) ≠ 0 by exact_mod_cast p.step_pos.ne')
    simpa only [d,natCast_zsmul] using h.map_eq
  have eq : d ⁻¹' W = frequencyWindow (p.step*j) t := by ext x; simp only [d,W,frequencyWindow,mem_preimage,mem_setOf_eq,← mul_smul,Nat.mul_comm j]
  have hV : (∫ x in W, dirichletMass p.length x ∂torusHaar) = ∫ x in frequencyWindow (p.step*j) t, ‖positiveSum p.points x‖ ∂torusHaar := by
    calc
      _ = ∫ x in W, dirichletMass p.length x ∂Measure.map d torusHaar := by rw [hmap]
      _ = _ := by rw [setIntegral_map (μ := torusHaar) (g := d) (f := dirichletMass p.length) hW (dirichletMass_continuous _).aestronglyMeasurable (continuous_id.nsmul p.step).aemeasurable,eq]; simp_rw [norm_progression_dirichlet]; rfl
  have hpos : 0 < p.length := by exact_mod_cast hpt.trans (lt_of_not_ge hsmall)
  have lower := (mul_le_mul_of_nonneg_left (dirichlet_half_arc p.length hpos hR.le) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((even_window_arc (dirichletMass p.length) (dirichletMass_continuous _) (fun _ => norm_nonneg _) (dirichletMass_even _) j hR.le hhalf hband).trans_eq hV)
  have eqlog : log ((p.length:ℝ)*R) = log ((p.length:ℝ)/t)-log (2*K) := by
    rw [← log_div (div_pos (by exact_mod_cast hpos) hpt).ne' (by positivity)]
    congr 1; dsimp [R]; ring
  rw [eqlog] at lower
  rw [max_eq_right (log_nonneg ((one_le_div hpt).mpr (lt_of_not_ge hsmall).le))]
  apply le_trans _ lower
  dsimp [sharpConstant]; ring_nf; rfl

/-- The actual single-class hypothesis for k = 1, including the empty
sum, either sign and progressions of length zero. -/
theorem single_linked_window_lower {K : ℝ} (hK : 1 ≤ K) (P : ProgressionSum) (q : ℕ) (t : ℝ)
    (hlen : P.length ≤ 1) (hq : 0 < q) (ht : 1 ≤ t)
    (hsteps : ∀ u ∈ P, u.progression.step ∣ q ∧ (q:ℝ) ≤ K*u.progression.step) :
    sharpConstant*max 0 (log ((activeSupport P).card/t))-sharpConstant*log (2*K) ≤
      ∫ x in frequencyWindow q t, ‖progressionSpectrum P x‖ ∂torusHaar := by
  classical
  cases P with
  | nil =>
    have hempty : activeSupport [] = ∅ := by ext x; simp [mem_activeSupport,value]
    rw [hempty]; simp only [Finset.card_empty,Nat.cast_zero,zero_div,log_zero,max_self,mul_zero,zero_sub]
    exact (neg_nonpos.mpr (mul_nonneg sharpConstant_pos.le (log_nonneg (by linarith)))).trans (integral_nonneg fun _ => norm_nonneg _)
  | cons u rest =>
    have hrest : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
    subst rest
    have hparts := hsteps u (by simp)
    have hs : activeSupport [u]=u.progression.points := by
      ext x
      rw [mem_activeSupport]
      by_cases h : x ∈ u.progression.points <;> cases hb : u.positive <;> simp [value,Term.value,indicator,h,hb]
    have heq (x : Torus) : ‖progressionSpectrum [u] x‖ = ‖positiveSum u.progression.points x‖ := by
      rw [progressionSpectrum_terms]
      simpa using norm_termSpectrum u x
    simp only [hs,AP.card_points,heq]
    exact single_progression_window u.progression hq hparts.1 hK ht hparts.2

theorem progression_sharp_lower (p : AP) :
    sharpConstant*max 0 (log p.length)-sharpConstant*log 2 ≤ fourierL1 p.points := by
  have bound := single_progression_window p p.step_pos (dvd_refl p.step) (K := 1) (t := 1) le_rfl le_rfl (by simp)
  simp only [div_one,mul_one] at bound
  rw [← mass_positiveSum]
  exact bound.trans (setIntegral_le_integral ((positiveSum _).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _))

/-- The remaining local bound, restricted to lists of two or more
signed progressions with comparable steps dividing a common modulus. -/
def MultipleLinkedWindowLower : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (P : ProgressionSum) (q : ℕ) (t : ℝ),
    2 ≤ P.length → P.length ≤ k → 0 < q → 1 ≤ t →
    (∀ u ∈ P, u.progression.step ∣ q ∧ (q:ℝ) ≤ K*u.progression.step) →
    sharpConstant*max 0 (log ((activeSupport P).card/t))-C ≤
      ∫ x in frequencyWindow q t, ‖progressionSpectrum P x‖ ∂torusHaar

theorem linkedWindowLower_of_multiple (h : MultipleLinkedWindowLower) : LinkedWindowLower := by
  intro k _ K hK
  let B := sharpConstant*log (2*K)
  obtain ⟨C,hC⟩ := h (max 2 k) (le_max_left ..) K hK
  refine ⟨max B C,(mul_nonneg sharpConstant_pos.le (log_nonneg (by linarith : 1 ≤ 2*K))).trans (le_max_left ..),?_⟩
  intro P q t hP hq ht hs
  by_cases small : P.length ≤ 1
  · exact (sub_le_sub_left (le_max_left B C) _).trans (single_linked_window_lower hK P q t small hq ht hs)
  · exact (sub_le_sub_left (le_max_right B C) _).trans (hC P q t (by omega) (hP.trans (le_max_right ..)) hq ht hs)

theorem strongLittlewood_of_multiple (gr : PrimeGreenRuzsa) (h : MultipleLinkedWindowLower) : StrongAsymptotic :=
  strongLittlewood_of_linked gr (linkedWindowLower_of_multiple h)

end Littlewood
