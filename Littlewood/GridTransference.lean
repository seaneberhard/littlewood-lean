module

public import Littlewood.GridApproximation

@[expose] public section

/-! Reduce Proposition 2.10 on the torus to a finite cyclic inverse theorem. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Littlewood

def cyclicOffsets {q : ℕ} : List (ZMod q × ℕ) → Finset (ZMod q)
  | [] => {0}
  | (j,L)::s => ((Finset.Icc (-(L:ℤ)) (L:ℤ)).image (fun i => i • j)) + cyclicOffsets s

def liftGridProgression {q : ℕ} [NeZero q] (s : List (ZMod q × ℕ)) : ThickProgression :=
  ⟨1/q,one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)),s.map (fun p => (ZMod.toAddCircle p.1,p.2))⟩

private theorem lift_offsets {q : ℕ} [NeZero q] (s : List (ZMod q × ℕ)) :
    ThickProgression.offsets (liftGridProgression s).steps = (cyclicOffsets s).image ZMod.toAddCircle := by
  induction s with
  | nil => simp [ThickProgression.offsets,liftGridProgression,cyclicOffsets]
  | cons p s ih =>
    obtain ⟨j,L⟩ := p
    change _ + ThickProgression.offsets (liftGridProgression s).steps =
      ((_ + cyclicOffsets s).image ZMod.toAddCircle)
    rw [Finset.image_add,ih]
    congr 1
    rw [Finset.image_image]; congr 1; funext i; exact (map_zsmul ZMod.toAddCircle i j).symm

theorem cells_subset_lift {q : ℕ} [NeZero q] (s : List (ZMod q × ℕ)) :
    gridSet q (cyclicOffsets s) ⊆ (liftGridProgression s).carrier := by
  intro x hx
  obtain ⟨u,hu,he⟩ := gridIndex_remainder q x
  refine ⟨(u:Torus),⟨u,⟨?_,hu.2.le⟩,rfl⟩,ZMod.toAddCircle (gridIndex q x),?_,?_⟩
  · exact (neg_nonpos.mpr (liftGridProgression s).radius_pos.le).trans hu.1
  · change _ ∈ ThickProgression.offsets (liftGridProgression s).steps
    rw [lift_offsets]; exact Finset.mem_image_of_mem _ hx
  · exact (add_comm _ _).trans he.symm

private theorem arc_mass_bound {r : ℝ} (hr : 0 < r) :
    torusHaar.real ((fun x : ℝ => (x:Torus)) '' Icc (-r) r) ≤ 2*r := by
  have hs : ((fun x : ℝ => (x:Torus)) '' Icc (-r) r) ⊆ Metric.closedBall 0 r := by
    rintro x ⟨u,hu,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply QuotientAddGroup.norm_mk_le_norm.trans
    exact abs_le.mpr hu
  apply (measureReal_mono (μ := torusHaar) hs).trans
  have hm : (volume : Measure Torus) = torusHaar := by
    simpa [torusHaar] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hm,Measure.real,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (le_min zero_le_one (by positivity))]
  exact min_le_right _ _

theorem lift_grid_volume {q : ℕ} [NeZero q] (s : List (ZMod q × ℕ)) :
    torusHaar.real (liftGridProgression s).carrier ≤ 2*((cyclicOffsets s).card/(q:ℝ)) := by
  let Q := liftGridProgression s
  have h := ThickProgression.finite_translates_volume (ThickProgression.offsets Q.steps)
    ((fun x : ℝ => (x:Torus)) '' Icc (-Q.radius) Q.radius)
  rw [ThickProgression.carrier,add_comm]
  apply h.trans
  have hc : ((ThickProgression.offsets Q.steps).card:ℝ) ≤ (cyclicOffsets s).card := by
    rw [lift_offsets]; exact_mod_cast Finset.card_image_le
  apply (mul_le_mul hc (arc_mass_bound Q.radius_pos) measureReal_nonneg (Nat.cast_nonneg _)).trans_eq
  change _*(2*(1/(q:ℝ))) = _; ring

/-- Prime cyclic finite-energy inverse statement, with a symmetric progression
and uniform bounds on rank, size, and captured points. -/
def PrimeCyclicInverse : Prop :=
  ∀ a Λ : ℝ, 0 < a → 0 < Λ → ∃ (c T : ℝ) (J : ℕ), 0 < c ∧ ∀ t : ℝ, T ≤ t → 0 < t →
    ∀ (q : ℕ) (hp : q.Prime) (W : Finset (ZMod q)), (W.card:ℝ)/q ≤ Λ/t →
      a/t^3 ≤ @cyclicEnergy q ⟨hp.ne_zero⟩ W/(q:ℝ)^3 →
      ∃ s : List (ZMod q × ℕ), s.length ≤ J ∧ (cyclicOffsets s).card/(q:ℝ) ≤ J/t ∧
        c/t ≤ (W ∩ cyclicOffsets s).card/(q:ℝ)

theorem thickInverse_of_cyclicInverse (hfinite : PrimeCyclicInverse) : ThickInverse := by
  intro a Λ ha hΛ
  obtain ⟨c,T,J,hc,hinv⟩ := hfinite (a/8) (Λ+1) (by positivity) (by positivity)
  refine ⟨c/2,T,2*J,by positivity,?_⟩
  intro t hT ht E hE hsize henergy
  let δ := min (1/t) (min (c/(2*t)) (a/(8*t^3)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q,hprime,W,_,hmiss,hextra⟩ := prime_grid_approx hE hδ 1
  haveI : NeZero q := ⟨hprime.ne_zero⟩
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hprime.pos
  let G := gridSet q W
  have hG := gridSet_measurable q W
  have hGsize : (W.card:ℝ)/q ≤ (Λ+1)/t := by
    rw [← gridSet_volume]
    have h := measureReal_diff_add_inter (μ := torusHaar) (s := G) hE
    have hi := measureReal_mono (μ := torusHaar) (inter_subset_right (s := G) (t := E))
    have hd := hextra.le.trans (min_le_left _ _)
    rw [add_div]; change torusHaar.real (G \ E) ≤ 1/t at hd
    linarith only [h,hi,hsize,hd]
  have hGenergy : (a/8)/t^3 ≤ cyclicEnergy W/(q:ℝ)^3 := by
    have hs := additiveEnergy_stability hE hG
    have hd : torusHaar.real (E \ G) ≤ a/(8*t^3) :=
      hmiss.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have half : (a/2)/t^3 ≤ additiveEnergy G := by
      change additiveEnergy E ≤ additiveEnergy G+4*torusHaar.real (E \ G) at hs
      rw [div_div]; linarith only [hs,henergy,hd,show a/(2*t^3) = (a/t^3)/2 by ring,
        show a/(8*t^3) = (a/t^3)/8 by ring]
    have hgrid := grid_energy_bound W
    apply (le_div_iff₀ (pow_pos hp 3)).mpr
    change (q:ℝ)^3*additiveEnergy G ≤ 4*cyclicEnergy W at hgrid
    calc
      _ = ((q:ℝ)^3*((a/2)/t^3))/4 := by ring
      _ ≤ ((q:ℝ)^3*additiveEnergy G)/4 := by gcongr
      _ ≤ _ := by linarith only [hgrid]
  obtain ⟨s,hrank,hcard,hcap⟩ := hinv t hT ht q hprime W hGsize hGenergy
  let Q := liftGridProgression s
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · change (List.map _ s).length ≤ 2*J
    simpa using hrank.trans (by omega : J ≤ 2*J)
  · have h := (lift_grid_volume s).trans (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 2))
    change t*torusHaar.real (liftGridProgression s).carrier ≤ _
    push_cast; rw [mul_comm]
    calc
      _ ≤ (2*((J:ℝ)/t))*t := mul_le_mul_of_nonneg_right h ht.le
      _ = _ := by field_simp
  · let X := gridSet q (W ∩ cyclicOffsets s)
    have hxG : X ⊆ G := fun _ hn => (Finset.mem_inter.mp hn).1
    have hxQ : X ⊆ Q.carrier := fun _ hn => cells_subset_lift s (Finset.mem_inter.mp hn).2
    have he := measureReal_diff_add_inter (μ := torusHaar) (s := X) hE
    have he₁ := measureReal_mono (μ := torusHaar) (diff_subset_diff_left (t := E) hxG)
    have he₂ := measureReal_mono (μ := torusHaar) (inter_subset_inter_left E hxQ)
    have hd : torusHaar.real (G \ E) ≤ c/(2*t) :=
      hextra.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [← gridSet_volume] at hcap
    change c/t ≤ torusHaar.real X at hcap
    linarith only [hcap,he,he₁,he₂,hd,show (c/2)/t = (c/t)/2 by ring,show c/(2*t) = (c/t)/2 by ring]

end Littlewood
