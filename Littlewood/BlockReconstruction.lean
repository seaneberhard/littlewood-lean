module

public import Littlewood.BlockLabels
public import Littlewood.RoundedReconstruction

@[expose] public section

/-! The block reconstruction and final rounding in Lemma 2.20, with
finite bounds for the number of progression terms and the squared error. -/
noncomputable section
open Finset
namespace Littlewood

theorem block_reconstruction {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → AP) (w : ι → ℝ)
    {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (a : Coefficients) (f v residual : ℤ → ℝ)
    (X J : Finset ℤ) (N : ℕ) (hnum : H*J.card+2*X.card ≤ H*N) (hscale : 8*I.card ≤ H)
    (hsparse : ∀ i ∈ I, (8*(I.card+1):ℝ)*q < (q.lcm (p i).step:ℕ))
    {M K c D : ℝ} (hv : ∀ x, |v x| ≤ M) (hc : ∀ x ∉ J, v x = v (x-q))
    (localOsc : ∀ x j : ℤ, |j| ≤ 2*H → |f (x+j*q)-f x| ≤ 1/16)
    (chainOsc : ∀ x j : ℤ, |j| ≤ ((N:ℤ)+2)*H → |f (x+j*q)-f x| ≤ K)
    (hr : ∀ F : Finset ℤ, ∑ x ∈ F, residual x^2 ≤ D)
    (good : ∀ x ∉ X, |(a x:ℝ)-(f x+v x)-(∑ i ∈ signature I p x,w i)| ≤ 1/16)
    (bad : ∀ x, |(a x:ℝ)-(f x+v x)-(∑ i ∈ signature I p x,w i)| ≤ |residual x|+c) :
    ∃ B T : ProgressionSum, B.length ≤ ⌈K+2*M+1⌉₊*N ∧ (∀ u ∈ B, u.progression.step = q) ∧
      T.length ≤ 3^I.card*⌈(∑ i ∈ I, |w i|)+1/2⌉₊ ∧ (∀ u ∈ T, IsIntersectionTerm I p u) ∧
      coeffApprox a (B++T) (2*D+2*(c+K+2*M+1/16+1/2)^2*(3*X.card+H*J.card)) := by
  classical
  let P := I.toList.map p
  have hlen : P.length = I.card := by simp [P]
  obtain ⟨V,hV,hJ,witness,hUnion⟩ := exceptional_block_cover hq hH X J P (by simpa [hlen] using hscale) (by
    intro u hu; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    simpa [hlen] using hsparse i (mem_toList.mp hi))
  have hVN : V.card ≤ N := (Nat.mul_le_mul_left_iff hH).mp (hV.trans hnum)
  let U (x : ℤ) := ∑ i ∈ signature I p x,w i
  have sample (y : ℤ) (hy : blockPos q H y = 0) (h : y ∉ V) :
      ∃ x ∈ (latticeBlock q H hq y).points, |(a x:ℝ)-(f x+v x)| ≤ 1/16 := by
    obtain ⟨x,hx,hX,hP⟩ := witness y hy h
    have he : signature I p x = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr; intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      exact hP (p i) (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩) hit
    exact ⟨x,hx,by simpa [he] using good x hX⟩
  have far (x j : ℤ) (hj : |j| ≤ ((V.card:ℤ)+2)*H) := chainOsc x j
    (hj.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_right hVN 2)) (Int.natCast_nonneg H)))
  obtain ⟨B,hB,hstep,near,away⟩ := stable_block_base hq hH a f v V J hv hc hJ localOsc far sample
  let Z := V.biUnion (fun y => (latticeBlock q H hq y).points)
  let E := X ∪ Z
  let L := c+K+2*M+1/16
  have off (x : ℤ) (hx : x ∉ E) : |(a x:ℝ)-value B x-U x| < 1/2 := by
    have hX : x ∉ X := fun h => hx (mem_union_left _ h)
    have hy : blockStart q H x ∉ V := fun h => hx (mem_union_right _ (mem_biUnion.mpr ⟨_,h,in_start_block hq hH x⟩))
    have he := good x hX; change |(a x:ℝ)-(f x+v x)-U x| ≤ _ at he
    obtain ⟨h₁,h₂⟩ := abs_le.mp he; obtain ⟨h₃,h₄⟩ := abs_le.mp (near x hy)
    rw [abs_lt]; constructor <;> linarith
  have on (x : ℤ) (_ : x ∈ E) : |(a x:ℝ)-value B x-U x| ≤ |residual x|+L := by
    have he := bad x; change |(a x:ℝ)-(f x+v x)-U x| ≤ _ at he
    obtain ⟨h₁,h₂⟩ := abs_le.mp he; obtain ⟨h₃,h₄⟩ := abs_le.mp (away x)
    dsimp only [L]; rw [abs_le]; constructor <;> linarith
  obtain ⟨T,hT,ht,_,hE⟩ := rounded_reconstruction I p w a B E residual (hr E) off on
  refine ⟨B,T,hB.trans (Nat.mul_le_mul_left _ hVN),hstep,hT,ht,?_⟩
  have hcount : E.card ≤ 3*X.card+H*J.card := by
    have H' := card_union_le X Z; change E.card ≤ _ at H'; change Z.card ≤ _ at hUnion; omega
  intro F; apply (hE F).trans
  dsimp only [L]; apply add_le_add_right; apply mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)

end Littlewood
