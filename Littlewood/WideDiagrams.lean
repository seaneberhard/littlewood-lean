module

public import Littlewood.IntervalRecovery
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-! Definition 4.12. A nonsimple Boolean ray forces two nonzero jumps
at least two columns apart. The opposite row supplies the third
vertex of a nondegenerate triangle in the actual Newton polygon. -/
noncomputable section
open Set
namespace Littlewood.Diagrams

private theorem Ray.first_true (r : Ray) : ∃ a : ℤ,r.coeff a=true ∧ ∀ k,r.coeff k=true → a ≤ k := by
  apply Int.exists_least_of_bdd _ ⟨r.right,r.above _ le_rfl⟩
  refine ⟨r.left,?_⟩; intro k hk; by_contra! low; rw [r.below _ low] at hk; contradiction

private theorem Ray.last_false (r : Ray) : ∃ b : ℤ,r.coeff b=false ∧ ∀ k,r.coeff k=false → k ≤ b := by
  apply Int.exists_greatest_of_bdd _ ⟨r.left-1,r.below _ (by omega)⟩
  refine ⟨r.right,?_⟩; intro k hk; by_contra! high; rw [r.above _ high.le] at hk; contradiction

theorem Ray.first_jump (r : Ray) : ∃ k,r.rowValue k ≠ r.rowValue (k-1) := by
  obtain ⟨a,ha,low⟩ := r.first_true
  have hn : r.coeff (a-1) ≠ true := fun h => by have := low _ h; omega
  exact ⟨a,by simp [Ray.rowValue,ha,hn]⟩

theorem Ray.separated_jumps (r : Ray) (h : ¬r.Simple) :
    ∃ a b : ℤ,1<b-a ∧ r.rowValue a ≠ r.rowValue (a-1) ∧ r.rowValue b ≠ r.rowValue (b-1) := by
  obtain ⟨a,ha,low⟩ := r.first_true
  obtain ⟨b,hb,high⟩ := r.last_false
  have hn : r.coeff (a-1) ≠ true := fun h => by have := low _ h; omega
  have hp : r.coeff (b+1)=true := by cases hv : r.coeff (b+1); have := high _ hv; omega; rfl
  have hab : a<b := by
    by_contra! no
    apply h; refine ⟨a,fun k => ⟨low k,?_⟩⟩; intro hk
    cases hv : r.coeff k
    · have bound := high _ hv
      have eq : k=a := by omega
      subst k; rw [hv] at ha; contradiction
    · rfl
  exact ⟨a,b+1,by omega,by simp [Ray.rowValue,ha,hn],by simp [Ray.rowValue,hp,hb]⟩

def Diagram.jumpSupport (G : Diagram) : Set (ℝ × ℝ) :=
  {p | ∃ k m : ℤ,G.rowValue k m ≠ G.rowValue (k-1) m ∧ p=((k:ℝ),(m:ℝ))}

def Diagram.newtonPolygon (G : Diagram) : Set (ℝ × ℝ) := convexHull ℝ G.jumpSupport

def Diagram.Wide (G : Diagram) : Prop :=
  (interior G.newtonPolygon).Nonempty ∧
    ∃ a b y : ℝ,1<b-a ∧ segment ℝ (a,y) (b,y) ⊆ G.newtonPolygon

private theorem triangle_interior {S : Set (ℝ × ℝ)} {a b c y v : ℝ}
    (A : (a,y) ∈ S) (B : (b,y) ∈ S) (C : (c,v) ∈ S) (ab : a ≠ b) (yv : y ≠ v) :
    (interior (convexHull ℝ S)).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  let L := affineSpan ℝ S
  have ha : (a,y) ∈ L := subset_affineSpan _ _ A
  have hb : (b,y) ∈ L := subset_affineSpan _ _ B
  have hc : (c,v) ∈ L := subset_affineSpan _ _ C
  have d₁ := AffineSubspace.vsub_mem_direction hb ha
  have d₂ := AffineSubspace.vsub_mem_direction hc ha
  apply top_unique
  rintro ⟨X,Y⟩ _
  let t := (Y-y)/(v-y)
  let s := (X-a-t*(c-a))/(b-a)
  have ht : t*(v-y)=Y-y := div_mul_cancel₀ _ (sub_ne_zero.mpr yv.symm)
  have hs : s*(b-a)=X-a-t*(c-a) := div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)
  have h := AffineSubspace.vadd_mem_of_mem_direction (L.direction.add_mem (L.direction.smul_mem s d₁) (L.direction.smul_mem t d₂)) ha
  apply Eq.mp _ h
  apply congrArg (· ∈ L)
  apply Prod.ext
  · change s*(b-a)+t*(c-a)+a=X; linarith only [hs]
  · change s*(y-y)+t*(v-y)+y=Y; rw [sub_self,mul_zero,zero_add,ht]; ring

theorem Diagram.wide_of_not_simple (G : Diagram) (h : ¬G.SimpleRays) : G.Wide := by
  have row₀ (k) (hk : G.α.rowValue k ≠ G.α.rowValue (k-1)) : ((k:ℝ),0) ∈ G.jumpSupport :=
    ⟨k,0,by simpa [Diagram.rowValue] using hk,by simp⟩
  have row₁ (k) (hk : G.β.rowValue k ≠ G.β.rowValue (k-1)) : ((k:ℝ),1) ∈ G.jumpSupport :=
    ⟨k,1,by simpa [Diagram.rowValue] using hk,by simp⟩
  have wide {a b c : ℤ} {y v : ℝ} (ab : 1<b-a) (yv : y ≠ v)
      (A : ((a:ℝ),y) ∈ G.jumpSupport) (B : ((b:ℝ),y) ∈ G.jumpSupport) (C : ((c:ℝ),v) ∈ G.jumpSupport) : G.Wide := by
    have gap : (1:ℝ)<b-a := by exact_mod_cast ab
    exact ⟨triangle_interior A B C (by linarith only [gap]) yv,_,_,_,gap,
      (convex_convexHull ℝ G.jumpSupport).segment_subset (subset_convexHull ℝ _ A) (subset_convexHull ℝ _ B)⟩
  by_cases left : G.α.Simple
  · obtain ⟨a,b,gap,A,B⟩ := G.β.separated_jumps (fun right => h ⟨left,right⟩)
    obtain ⟨c,C⟩ := G.α.first_jump
    exact wide gap one_ne_zero (row₁ a A) (row₁ b B) (row₀ c C)
  · obtain ⟨a,b,gap,A,B⟩ := G.α.separated_jumps left
    obtain ⟨c,C⟩ := G.β.first_jump
    exact wide gap zero_ne_one (row₀ a A) (row₀ b B) (row₁ c C)

end Littlewood.Diagrams
