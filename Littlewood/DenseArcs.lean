module

public import Littlewood.ProgressionGrowth
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

/-! Lemma 2.12 by connectedness and packing. Successive dilates of Q
contain their predecessors in their interiors. If a connected arc reaches
far enough, points in alternate shells give many disjoint translates of
the dense intersection, all inside the doubled arc. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Littlewood

theorem ThickProgression.dilate_interior (Q : ThickProgression) (n : ℕ) :
    n • Q.carrier ⊆ interior ((n+1) • Q.carrier) := by
  let U := (fun a : ℝ => (a:Torus)) '' Ioo (-Q.radius) Q.radius
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hu : (0:Torus) ∈ U := ⟨0,⟨neg_lt_zero.mpr Q.radius_pos,Q.radius_pos⟩,rfl⟩
  have hq : U ⊆ Q.carrier := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨(a:Torus),⟨a,⟨ha.1.le,ha.2.le⟩,rfl⟩,0,ThickProgression.offsets_zero Q.steps,add_zero _⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (((isOpenMap_add_left x) U hU).mem_nhds
    (show x ∈ (fun y : Torus => x+y) '' U from ⟨0,hu,add_zero _⟩))
  rw [succ_nsmul]
  rintro _ ⟨y,hy,rfl⟩
  exact add_mem_add hx (hq hy)

/-- If a connected set meets Q and leaves a large dilate, it crosses each
intermediate shell. The inner and outer closed sets are disjoint. -/
private theorem shell_point (Q : ThickProgression) {I : Set Torus} (hI : IsPreconnected I)
    {b x : Torus} (hb : b ∈ I) (hbQ : b ∈ Q.carrier) (hx : x ∈ I)
    (k : ℕ) (hout : x ∉ (k+2) • Q.carrier) :
    ∃ z ∈ I, z ∈ (k+2) • Q.carrier ∧ z ∉ (k+1) • Q.carrier := by
  let U := (k+1) • Q.carrier
  let V := (k+2) • Q.carrier
  have hc : IsClosed U := by
    rw [show U=(Q.dilate k).carrier from Q.sumset_carrier_dilate k]
    exact (Q.dilate k).compact_carrier.isClosed
  have hu : b ∈ U := Q.sumset_mono (m := 1) (by omega : 1 ≤ k+1) (by simpa using hbQ)
  by_contra! h
  have hcov : I ⊆ U ∪ (interior V)ᶜ := by
    intro y hy; by_cases hin : y ∈ V
    · exact Or.inl (h y hy hin)
    · exact Or.inr (fun hz => hin (interior_subset hz))
  obtain ⟨y,_,h₁,h₂⟩ := isPreconnected_closed_iff.mp hI U (interior V)ᶜ hc isOpen_interior.isClosed_compl hcov
    ⟨b,hb,hu⟩ ⟨x,hx,fun h => hout (interior_subset h)⟩
  exact h₂ (Q.dilate_interior (k+1) h₁)

/-- Connected-set version of the density lemma. The doubling assumption
concerns only I. The integer is independent of the rank of Q. -/
theorem connected_dense_dilate (Q : ThickProgression) {I : Set Torus} (hI : IsPreconnected I)
    (hM : MeasurableSet (Q.carrier ∩ I)) (hdbl : torusHaar.real (I+I) ≤ 2*torusHaar.real I)
    {c : ℝ} (hc : 0 < c) (hd : c*torusHaar.real I < torusHaar.real (Q.carrier ∩ I)) :
    I ⊆ (4*⌈2/c⌉₊+1) • Q.carrier := by
  classical
  let M := ⌈2/c⌉₊
  let W := Q.carrier ∩ I
  have hW : 0 < torusHaar.real W := (mul_nonneg hc.le measureReal_nonneg).trans_lt hd
  have hne : W.Nonempty := by
    by_contra! h; simp [h] at hW
  obtain ⟨b,hb⟩ := hne
  intro x hx
  by_contra hout
  have hz (i : Fin M) : ∃ z ∈ I, z ∈ (4*i.val+2) • Q.carrier ∧ z ∉ (4*i.val+1) • Q.carrier := by
    apply shell_point Q hI hb.2 hb.1 hx
    exact fun h => hout (Q.sumset_mono (by change 4*i.val+2 ≤ 4*M+1; omega) h)
  choose z hI' hu hl using hz
  let B (i : Fin M) := translateSet (z i) W
  have sep (i j : Fin M) (hij : i < j) : Disjoint (B i) (B j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,h⟩
    apply hl j
    have hy : z j ∈ (4*i.val+2+1+1) • Q.carrier := by
      rw [succ_nsmul,succ_nsmul]
      exact ⟨z i+v,add_mem_add (hu i) hv.1,-w,ThickProgression.neg_mem hw.1,by
        change z j+w=z i+v at h; rw [← h]; simp⟩
    exact Q.sumset_mono (by have := hij; omega) hy
  have dis : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint B := by
    intro i _ j _ h; rcases lt_or_gt_of_ne h with hij | hji
    · exact sep i j hij
    · exact (sep j i hji).symm
  have hm (i : Fin M) : MeasurableSet (B i) :=
    (Homeomorph.addLeft (z i)).measurableEmbedding.measurableSet_image' hM
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin M)), B i) ⊆ I+I := by
    intro y hy; obtain ⟨i,_,v,hv,rfl⟩ := (by simpa only [mem_iUnion,exists_prop,B,translateSet,mem_image] using hy :
      ∃ i : Fin M, i ∈ (Finset.univ : Finset (Fin M)) ∧ ∃ v ∈ W, z i+v=y)
    exact add_mem_add (hI' i) hv.2
  have hpack := (measureReal_mono (μ := torusHaar) hsub).trans hdbl
  rw [measureReal_biUnion_finset dis (fun i _ => hm i)] at hpack
  simp only [B,translateSet,ThickProgression.translate_volume,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hpack
  have hm' : 2 ≤ (M:ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hpos : 0 < (M:ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hm') hc.le
  nlinarith only [mul_lt_mul_of_pos_left hd hpos,mul_le_mul_of_nonneg_right hm' (measureReal_nonneg (μ := torusHaar) (s := I)),hpack]

def closedCircleArc (a b : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Icc a b

theorem arc_doubling (a b : ℝ) :
    torusHaar.real (closedCircleArc a b+closedCircleArc a b) ≤ 2*torusHaar.real (closedCircleArc a b) := by
  let I := closedCircleArc a b
  have hcov : I+I ⊆ translateSet (a:Torus) I ∪ translateSet (b:Torus) I := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    by_cases h : u+v ≤ a+b
    · left
      refine ⟨((u+v-a:ℝ):Torus),⟨u+v-a,⟨by linarith [hu.1,hv.1],by linarith⟩,rfl⟩,?_⟩
      change (a:Torus)+((u+v-a:ℝ):Torus)=(u:Torus)+(v:Torus)
      rw [← QuotientAddGroup.mk_add,← QuotientAddGroup.mk_add]; congr 1; ring
    · right
      refine ⟨((u+v-b:ℝ):Torus),⟨u+v-b,⟨by linarith,by linarith [hu.2,hv.2]⟩,rfl⟩,?_⟩
      change (b:Torus)+((u+v-b:ℝ):Torus)=(u:Torus)+(v:Torus)
      rw [← QuotientAddGroup.mk_add,← QuotientAddGroup.mk_add]; congr 1; ring
  exact ((measureReal_mono hcov).trans (measureReal_union_le _ _)).trans_eq (by
    simp only [translateSet,ThickProgression.translate_volume,two_mul,I])

/-- Lemma 2.12 for a closed arc, including arcs crossing the origin. -/
theorem dense_arc_dilate (Q : ThickProgression) (a b : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : c*torusHaar.real (closedCircleArc a b) < torusHaar.real (Q.carrier ∩ closedCircleArc a b)) :
    closedCircleArc a b ⊆ (4*⌈2/c⌉₊+1) • Q.carrier :=
  connected_dense_dilate Q (isPreconnected_Icc.image _ (AddCircle.continuous_mk' (1:ℝ)).continuousOn)
    (Q.compact_carrier.measurableSet.inter (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).measurableSet)
    (arc_doubling a b) hc hd

/-- Open and half-open endpoint conventions give the same density test.
The conclusion contains the entire closed arc in each case. -/
theorem dense_arc_endpoints (Q : ThickProgression) (a b : ℝ) {I : Set Torus}
    (ho : (fun z : ℝ => (z:Torus)) '' Ioo a b ⊆ I) (hi : I ⊆ closedCircleArc a b)
    {c : ℝ} (hc : 0 < c) (hd : c*torusHaar.real I < torusHaar.real (Q.carrier ∩ I)) :
    closedCircleArc a b ⊆ (4*⌈2/c⌉₊+1) • Q.carrier := by
  have hu : closedCircleArc a b ⊆ I ∪ {(a:Torus),(b:Torus)} := by
    rintro _ ⟨y,hy,rfl⟩
    rcases hy.1.eq_or_lt with h | h
    · simp [← h]
    rcases hy.2.eq_or_lt with e | e
    · simp [e]
    · exact Or.inl (ho ⟨y,⟨h,e⟩,rfl⟩)
  have hvol := (measureReal_mono (μ := torusHaar) hu).trans (measureReal_union_le _ _)
  haveI : NullSingletonClass torusHaar := by
    have hvol' : (volume : Measure Torus) = torusHaar := by
      simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
    constructor; intro x
    rw [← hvol',← Metric.closedBall_zero,AddCircle.volume_closedBall]
    norm_num
  have hz : torusHaar.real {(a:Torus),(b:Torus)} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ((Set.finite_singleton _).insert _).measure_zero _
  rw [hz,add_zero] at hvol
  exact dense_arc_dilate Q a b hc ((mul_le_mul_of_nonneg_left hvol hc.le).trans_lt
    (hd.trans_le (measureReal_mono (Set.inter_subset_inter_right _ hi))))

end Littlewood
