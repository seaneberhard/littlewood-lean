module

public import Littlewood.CommonStep

@[expose] public section

/-! Project onto one residue class by a finite average of translations.
The frequency window is invariant under all of those translations. -/
noncomputable section
open Finset MeasureTheory
namespace Littlewood

theorem char_at_grid {q : ℕ} [NeZero q] (n : ℤ) (j : ZMod q) :
    fourier n (ZMod.toAddCircle j) = ZMod.stdAddChar (j*(n:ZMod q)) := by
  change ((AddCircle.toCircle (n • ZMod.toAddCircle j)):ℂ)=_
  rw [← map_zsmul,ZMod.stdAddChar_apply,ZMod.toCircle]
  change ((AddCircle.toCircle (ZMod.toAddCircle (n • j))):ℂ) = ↑(AddCircle.toCircle (ZMod.toAddCircle (j*(n:ZMod q))))
  rw [zsmul_eq_mul,mul_comm]

private theorem grid_orthogonality {q : ℕ} [NeZero q] (b : ZMod q) (n : ℤ) :
    ∑ j : ZMod q, ZMod.stdAddChar (j*(-b))*fourier n (ZMod.toAddCircle j) =
      if (n:ZMod q)=b then (q:ℂ) else 0 := by
  simp_rw [char_at_grid,← AddChar.map_add_eq_mul,← mul_add,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [neg_add_eq_zero,ZMod.card,eq_comm]

/-- A Fourier projection onto any residue modulo q is an L¹ contraction
on the actual closed window. -/
theorem residue_window_projection {q : ℕ} [NeZero q] (b : ZMod q) (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    (∫ x in frequencyWindow q t, ‖trigPoly (S.filter (fun n => (n:ZMod q)=b)) c x‖ ∂torusHaar) ≤
      ∫ x in frequencyWindow q t, ‖trigPoly S c x‖ ∂torusHaar := by
  let V := frequencyWindow q t
  have hmV : MeasurableSet V := measurableSet_le (continuous_id.nsmul q).norm.measurable measurable_const
  let F (x : Torus) := ‖trigPoly S c x‖
  let G (x : Torus) := ‖trigPoly (S.filter (fun n => (n:ZMod q)=b)) c x‖
  have eq (x : Torus) : (∑ j : ZMod q, ZMod.stdAddChar (j*(-b))*trigPoly S c (ZMod.toAddCircle j+x)) =
      (q:ℂ)*trigPoly (S.filter (fun n => (n:ZMod q)=b)) c x := by
    have add (n : ℤ) (j : ZMod q) : fourier n (ZMod.toAddCircle j+x)=fourier n (ZMod.toAddCircle j)*fourier n x := by
      simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
    simp_rw [trigPoly_apply,add,mul_sum]; rw [sum_comm,sum_filter]
    apply sum_congr rfl; intro n _
    rw [show (∑ j : ZMod q,ZMod.stdAddChar (j*(-b))*(c n*(fourier n (ZMod.toAddCircle j)*fourier n x))) =
       (∑ j : ZMod q,ZMod.stdAddChar (j*(-b))*fourier n (ZMod.toAddCircle j))*(c n*fourier n x) by rw [sum_mul]; apply sum_congr rfl; intros; ring,grid_orthogonality]
    split <;> simp
  have point (x : Torus) : (q:ℝ)*G x ≤ ∑ j : ZMod q,F (ZMod.toAddCircle j+x) := by
    have tri := norm_sum_le univ (fun j : ZMod q => ZMod.stdAddChar (j*(-b))*trigPoly S c (ZMod.toAddCircle j+x))
    rw [eq,norm_mul,Complex.norm_natCast] at tri
    simpa only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,F,G] using tri
  have shift (j : ZMod q) : (∫ x in V,F (ZMod.toAddCircle j+x) ∂torusHaar) = ∫ x in V,F x ∂torusHaar := by
    have modzero : q • ZMod.toAddCircle j=0 := by rw [← map_nsmul,nsmul_eq_mul]; simp
    have invV (x : Torus) : ZMod.toAddCircle j+x ∈ V ↔ x ∈ V := by simp only [V,frequencyWindow,Set.mem_setOf_eq,nsmul_add,modzero,zero_add]
    have pind (x : Torus) : V.indicator (fun y => F (ZMod.toAddCircle j+y)) x=V.indicator F (ZMod.toAddCircle j+x) := by
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((invV x).mpr hx)]
      · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (invV x).mp hx)]
    rw [← integral_indicator hmV,← integral_indicator hmV]; simp_rw [pind]
    exact integral_add_left_eq_self (μ := torusHaar) (V.indicator F) _
  have integr (j : ZMod q) : IntegrableOn (fun x => F (ZMod.toAddCircle j+x)) V torusHaar :=
    ((((trigPoly S c).continuous.norm.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).integrableOn
  have h := integral_mono (μ := torusHaar.restrict V)
    (((continuous_const.mul (trigPoly _ c).continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn)
    (integrable_finsetSum _ (fun j _ => integr j)) point
  change (∫ x in V, (q:ℝ) * G x ∂torusHaar) ≤ ∫ x in V, ∑ j, F (ZMod.toAddCircle j+x) ∂torusHaar at h
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => integr j)] at h
  simp only [shift,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast NeZero.pos q : (0:ℝ) < q)

end Littlewood
