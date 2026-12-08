module

public import Littlewood.StoppingEstimate

@[expose] public section

/-! Bisection to a finite mesh. The error at the finest scale is charged to
an open neighbourhood minus the compact progression. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Pointwise
namespace Littlewood

private theorem two_term_CS {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a*Real.sqrt c+Real.sqrt b*Real.sqrt d ≤ Real.sqrt (a+b)*Real.sqrt (c+d) := by
  have h₁ (i : Bool) : 0 ≤ cond i a b := by cases i <;> assumption
  have h₂ (i : Bool) : 0 ≤ cond i c d := by cases i <;> assumption
  simpa [Fintype.sum_bool,add_comm] using Real.sum_sqrt_mul_sqrt_le Finset.univ h₁ h₂

def cellCost (f : Torus → ℂ) (E : Set Torus) (ε L : ℝ) (I : Set Torus) :=
  2*ε*L*arcMass f I + L^2*torusHaar.real (E ∩ I)

private theorem join_cells {f u : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hu : MemLp u 2 torusHaar)
    {I J : Set Torus} (hJ : MeasurableSet J) (hd : Disjoint I J) {E : Set Torus} (hE : MeasurableSet E)
    {ε L C : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hi : ‖arcPair f u I‖ ≤ Real.sqrt (cellCost f E ε L I)*Real.sqrt (arcEnergy u I)+C*arcMass f I)
    (hj : ‖arcPair f u J‖ ≤ Real.sqrt (cellCost f E ε L J)*Real.sqrt (arcEnergy u J)+C*arcMass f J) :
    ‖arcPair f u (I ∪ J)‖ ≤ Real.sqrt (cellCost f E ε L (I ∪ J))*Real.sqrt (arcEnergy u (I ∪ J)) + C*arcMass f (I ∪ J) := by
  have hm := (hf.integrable (by norm_num : (1:ENNReal) ≤ 2)).norm
  have he := hu.integrable_norm_pow (p := 2) (by decide)
  have hp := pair_integrable hf hu
  have mass : arcMass f (I ∪ J) = arcMass f I+arcMass f J := setIntegral_union hd hJ hm.integrableOn hm.integrableOn
  have energy : arcEnergy u (I ∪ J) = arcEnergy u I+arcEnergy u J := setIntegral_union hd hJ he.integrableOn he.integrableOn
  have cost : cellCost f E ε L (I ∪ J) = cellCost f E ε L I+cellCost f E ε L J := by
    have hd' : Disjoint (E ∩ I) (E ∩ J) := hd.mono inter_subset_right inter_subset_right
    simp only [cellCost,mass,inter_union_distrib_left,measureReal_union (μ := torusHaar) hd' (hE.inter hJ)]; ring
  have pos (S : Set Torus) : 0 ≤ cellCost f E ε L S := by unfold cellCost arcMass; positivity
  have posE (S : Set Torus) : 0 ≤ arcEnergy u S := integral_nonneg (fun _ => sq_nonneg _)
  have hcs := two_term_CS (pos I) (pos J) (posE I) (posE J)
  rw [cost,energy,mass,show arcPair f u (I ∪ J) = arcPair f u I+arcPair f u J from setIntegral_union hd hJ hp.integrableOn hp.integrableOn]
  linarith only [norm_add_le (arcPair f u I) (arcPair f u J),hi,hj,hcs]

theorem stopping_tree_estimate (Q : ThickProgression) {ε Γ L M mesh : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hΓ : 2 ≤ Γ) (hL : 0 ≤ L) (hM : 0 ≤ M) {U : Set Torus} (hU : IsOpen U)
    (hmesh : Metric.thickening mesh Q.carrier ⊆ U)
    {f g : Torus → ℂ} (hf : MemLp f 2 torusHaar) (hg : MemLp g 2 torusHaar)
    (hfs : Function.support f ⊆ Q.carrier) (hfB : ∀ x, ‖f x‖ ≤ L)
    (hgs : Disjoint (Function.support g) (localizationDilation ε Γ • Q.carrier)) (hgB : ∀ x, ‖g x‖ ≤ M)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hdepth : b-a < (2:ℝ)^n*mesh)
    (hupper : torusHaar.real (Q.carrier ∩ circleCell a b) ≤ 2*ε*torusHaar.real (circleCell a b)) :
    ‖arcPair f (lowerProjection g hg 0) (circleCell a b)‖ ≤
      Real.sqrt (cellCost f (U \ Q.carrier) ε L (circleCell a b))*Real.sqrt (arcEnergy (lowerProjection g hg 0) (circleCell a b)) +
      (16*Real.pi/Γ*M)*arcMass f (circleCell a b) := by
  have hQ := Q.compact_carrier.measurableSet
  let u := lowerProjection g hg 0
  let E := U \ Q.carrier
  let C := 16*Real.pi/Γ*M
  have hΓpos : 0 < Γ := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu := Lp.memLp u
  induction n generalizing a b
  all_goals
    let I := circleCell a b
    have hI := circleCell_measurable a b
    have hv := circleCell_volume ha hab.le hb
    have hm : 0 ≤ arcMass f I := integral_nonneg fun _ => norm_nonneg _
    have hd : 0 < (b-a)/2 := by linarith
    by_cases hden : ε*torusHaar.real I < torusHaar.real (Q.carrier ∩ I)
    case pos =>
      have hin := dense_cell_enlargement Q ha hab hb hε (by linarith : 1 ≤ Γ) hden
      have hfar : Function.support g ⊆ {x | Γ*((b-a)/2) ≤ dist x (((a+b)/2:ℝ):Torus)} := by
        intro x hx; change Γ*((b-a)/2) ≤ dist x _
        exact le_of_lt (lt_of_not_ge (fun hx' => Set.disjoint_left.mp hgs hx (hin hx')))
      have hm' := (arcMass_le hQ (hf.integrable (by norm_num)) hfs hfB (I := I)).trans (mul_le_mul_of_nonneg_left hupper hL)
      have H := dense_leaf_pairing hI (hv.symm ▸ sub_pos.mpr hab) hf hg hM hd hΓ
        (by linarith only [hm'] : arcMass f I ≤ 2*ε*L*torusHaar.real I) circleCell_in_ball hfar hgB
      apply H.trans; apply add_le_add_left; apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg L) measureReal_nonneg))
    push_neg at hden
  ·
    have hmeasure : torusHaar.real (Q.carrier ∩ I) ≤ torusHaar.real (E ∩ I) := by
      rcases (Q.carrier ∩ I).eq_empty_or_nonempty with he | ⟨y,hy⟩
      · rw [he,measureReal_empty]; exact measureReal_nonneg
      have hIU : I ⊆ U := fun x hx => hmesh (Metric.mem_thickening_iff.mpr ⟨y,hy.1,
        (cell_diameter hx hy.2).trans_lt (by simpa using hdepth)⟩)
      have he : E ∩ I = I \ (Q.carrier ∩ I) := by
        ext x; constructor <;> rintro ⟨h,k⟩
        · exact ⟨k,fun ⟨h',_⟩ => h.2 h'⟩
        · exact ⟨⟨hIU h,fun h' => k ⟨h',h⟩⟩,h⟩
      rw [he,measureReal_diff inter_subset_right (hQ.inter hI)]
      nlinarith only [hden,mul_le_mul_of_nonneg_right hε' (measureReal_nonneg (μ := torusHaar) (s := I))]
    apply (pairing_Cauchy (hf.restrict I) (hu.restrict I)).trans
    apply (le_add_of_nonneg_right (mul_nonneg hC hm) : _ ≤ _).trans' 
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _); apply Real.sqrt_le_sqrt
    have he := (arcEnergy_le hQ hf hfs hfB (I := I)).trans (mul_le_mul_of_nonneg_left hmeasure (sq_nonneg L))
    exact he.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε.le) hL) hm))
  · rename_i n ih
    let m := (a+b)/2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have split := circleCell_split ham.le hmb.le
    have up {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 1) (hlen : 2*(j-i) = b-a)
        (hsub : circleCell i j ⊆ I) :
        torusHaar.real (Q.carrier ∩ circleCell i j) ≤ 2*ε*torusHaar.real (circleCell i j) := by
      apply ((measureReal_mono (inter_subset_inter_right _ hsub)).trans hden).trans
      change ε*torusHaar.real (circleCell a b) ≤ _
      rw [hv,circleCell_volume hi hij.le hj,← hlen]; ring_nf; rfl
    have h₁ : circleCell a m ⊆ I := by dsimp [I]; rw [split]; exact subset_union_left
    have h₂ : circleCell m b ⊆ I := by dsimp [I]; rw [split]; exact subset_union_right
    rw [pow_succ] at hdepth
    have ha' := ih ha ham (hmb.le.trans hb) (by dsimp [m]; linarith only [hdepth] : m-a < 2^n*mesh)
      (up ha ham (hmb.le.trans hb) (by dsimp [m]; ring) h₁)
    have hb' := ih (ha.trans ham.le) hmb hb (by dsimp [m]; linarith only [hdepth] : b-m < 2^n*mesh)
      (up (ha.trans ham.le) hmb hb (by dsimp [m]; ring) h₂)
    rw [split]
    exact join_cells hf hu (circleCell_measurable m b) (circleCell_disjoint a m b)
      (hU.measurableSet.diff hQ) hε.le hL ha' hb'

end Littlewood
