module

public import Littlewood.WideDiagrams

@[expose] public section

/-! Bisection can continue until the Newton polygon has horizontal width
at most one. Track the finitely many extra sites as well as both rays. -/
open Set Finset
namespace Littlewood.Diagrams

private def inWindow (G : Diagram) (a L : ℤ) : Prop :=
  G.α.Window a (a+L) ∧ G.β.Window a (a+L) ∧
  ∀ p ∈ G.extra,a ≤ p.1 ∧ p.1<a+L

private theorem unit_not_wide {G : Diagram} {a : ℤ} (w : inWindow G a 1) : ¬G.Wide := by
  have before (k m : ℤ) (hk : k<a) : G.rowValue k m=0 := by
    have no : (k,m) ∉ G.extra := fun h => (not_le.mpr hk) (w.2.2 _ h).1
    simp [Diagram.rowValue,Ray.rowValue,w.1.1 k hk,w.2.1.1 k hk,no]
  have after (k m : ℤ) (hk : a+1 ≤ k) : G.rowValue k m=if m=0 then 1 else if m=1 then -1 else 0 := by
    have no : (k,m) ∉ G.extra := fun h => (not_lt.mpr hk) (w.2.2 _ h).2
    simp [Diagram.rowValue,Ray.rowValue,w.1.2 k hk,w.2.1.2 k hk,no]
  let f (x : ℝ × ℝ) := x.1
  have lin : IsLinearMap ℝ f := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have strip : G.newtonPolygon ⊆ {x | (a:ℝ) ≤ f x} ∩ {x | f x ≤ (a:ℝ)+1} := by
    apply convexHull_min _ ((convex_halfSpace_ge lin _).inter (convex_halfSpace_le lin _))
    rintro _ ⟨k,m,jump,rfl⟩
    have left : a ≤ k := by
      by_contra! hk; exact jump ((before k m hk).trans (before (k-1) m (by omega)).symm)
    have right : k ≤ a+1 := by
      by_contra! hk; exact jump ((after k m (by omega)).trans (after (k-1) m (by omega)).symm)
    change (a:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ (a:ℝ)+1
    exact ⟨by exact_mod_cast left,by exact_mod_cast right⟩
  rintro ⟨_,u,v,y,width,seg⟩
  have l : (a:ℝ) ≤ u := (strip (seg (left_mem_segment ℝ (u,y) (v,y)))).1
  have r : v ≤ (a:ℝ)+1 := (strip (seg (right_mem_segment ℝ (u,y) (v,y)))).2
  linarith only [width,l,r]

private theorem pass_window {G : Diagram} {a L : ℤ} (w : inWindow G a (2*L)) (i : ℤ) :
    inWindow (G.part i) ((a-i+1)/2) L := by
  have ray {r : Ray} (h : r.Window a (a+2*L)) : (r.part i).Window ((a-i+1)/2) ((a-i+1)/2+L) :=
    ⟨fun k hk => h.1 _ (by omega),fun k hk => h.2 _ (by omega)⟩
  refine ⟨ray w.1,ray w.2.1,?_⟩
  rintro ⟨k,m⟩ h
  obtain ⟨low,high⟩ := w.2.2 _ ((mem_extra_part_iff G i k m).mp h)
  change a ≤ 2*k+i at low
  change 2*k+i<a+2*L at high
  change _ ≤ k ∧ k < _; omega

/-- Induction whose terminal diagrams are nonwide, including diagrams
with simple rays and extra sites far outside the transition of either ray. -/
theorem dyadic_induction_nonwide (P : Diagram → Prop)
    (base : ∀ G,¬G.Wide → P G)
    (step : ∀ G,G.Wide → P (G.part 0) → P (G.part 1) → P G) : ∀ G,P G := by
  have run (n : ℕ) : ∀ G a,inWindow G a (2^n) → P G := by
    induction n with
    | zero => intro G a w; exact base G (unit_not_wide (by simpa using w))
    | succ n ih =>
      intro G a w; by_cases wide : G.Wide
      · have child (i : ℤ) := ih (G.part i) _ (pass_window (by simpa [pow_succ,mul_comm] using w : inWindow G a (2*2^n)) i)
        exact step G wide (child 0) (child 1)
      · exact base G wide
  intro G
  let R := ∑ p ∈ G.extra,|p.1|
  let a := min (min G.α.left G.β.left) (-R)
  let b := max (max G.α.right G.β.right) (R+1)
  obtain ⟨n,nb⟩ := pow_unbounded_of_one_lt (b-a) (by decide : (1:ℤ)<2)
  have al : a ≤ G.α.left := (min_le_left ..).trans (min_le_left ..)
  have bl : a ≤ G.β.left := (min_le_left ..).trans (min_le_right ..)
  have ar : G.α.right ≤ b := (le_max_left ..).trans (le_max_left ..)
  have br : G.β.right ≤ b := (le_max_right ..).trans (le_max_left ..)
  apply run n G a
  refine ⟨⟨fun k hk => G.α.below k (hk.trans_le al),fun k hk => G.α.above k (by omega)⟩,
    ⟨fun k hk => G.β.below k (hk.trans_le bl),fun k hk => G.β.above k (by omega)⟩,?_⟩
  intro p hp
  have r : |p.1| ≤ R := single_le_sum (fun q (_ : q ∈ G.extra) => abs_nonneg q.1) hp
  have l : a ≤ -R := min_le_right ..; have h : R+1 ≤ b := le_max_right ..
  obtain ⟨lo,hi⟩ := abs_le.mp r; omega

end Littlewood.Diagrams
