module

public import Littlewood.CyclicGrid
public import Littlewood.AdditiveEnergy

@[expose] public section

/-! Transfer of continuous additive energy to additive energy of the cell indices. -/
noncomputable section
open MeasureTheory Set
namespace Littlewood

variable {q : ℕ} [NeZero q]

def pairStarts (W : Finset (ZMod q)) (k : ZMod q) := W.filter (fun j => k-j ∈ W)

def pairCount (W : Finset (ZMod q)) (k : ZMod q) : ℝ := (pairStarts W k).card

def cyclicEnergy (W : Finset (ZMod q)) : ℝ := ∑ k, pairCount W k ^ 2

theorem grid_overlap_bound (W : Finset (ZMod q)) (x : Torus) :
    setConv (gridSet q W) x ≤ (pairCount W (gridIndex q x)+pairCount W (gridIndex q x-1))/(q:ℝ) := by
  let k := gridIndex q x
  rw [setConv_overlap (gridSet_measurable q W)]
  have hs : {y | y ∈ gridSet q W ∧ x-y ∈ gridSet q W} ⊆
      gridSet q (pairStarts W k ∪ pairStarts W (k-1)) := by
    intro y hy
    obtain ⟨hy,hd⟩ := hy
    change gridIndex q y ∈ W at hy
    change gridIndex q y ∈ pairStarts W k ∪ pairStarts W (k-1)
    change gridIndex q (x-y) ∈ W at hd
    have hc := gridIndex_carry q y (x-y)
    rw [add_sub_cancel] at hc
    rcases hc with h | h
    · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
      exact ⟨hy,by convert hd using 1; change k-gridIndex q y = _; dsimp [k]; rw [h]; abel⟩
    · apply Finset.mem_union_right; apply Finset.mem_filter.mpr
      exact ⟨hy,by convert hd using 1; change k-1-gridIndex q y = _; dsimp [k]; rw [h]; abel⟩
  apply (measureReal_mono hs).trans
  rw [gridSet_volume]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold pairCount; exact_mod_cast Finset.card_union_le (pairStarts W k) (pairStarts W (k-1))

theorem grid_energy_bound (W : Finset (ZMod q)) :
    (q:ℝ)^3*additiveEnergy (gridSet q W) ≤ 4*cyclicEnergy W := by
  let F (k : ZMod q) := (2/(q:ℝ)^2)*(pairCount W k^2+pairCount W (k-1)^2)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hi : Integrable (fun x => F (gridIndex q x)) torusHaar := by
    apply (MemLp.of_bound (p := 1) ((measurable_of_countable F).comp (gridIndex_measurable q)).aestronglyMeasurable (∑ j, ‖F j‖) ?_).integrable le_rfl
    exact ae_of_all _ fun x => Finset.single_le_sum (fun j _ => norm_nonneg (F j)) (Finset.mem_univ (gridIndex q x))
  have hb : additiveEnergy (gridSet q W) ≤ ∫ x, F (gridIndex q x) ∂torusHaar := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    apply ae_of_all; intro x
    have h₀ : 0 ≤ setConv (gridSet q W) x := by rw [setConv_overlap (gridSet_measurable q W)]; positivity
    apply (pow_le_pow_left₀ h₀ (grid_overlap_bound W x) 2).trans
    dsimp only [F]; rw [div_pow,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (sq_pos_of_pos hq)]
    nlinarith only [sq_nonneg (pairCount W (gridIndex q x)-pairCount W (gridIndex q x-1))]
  rw [grid_integral q] at hb
  have hs : (∑ k : ZMod q, pairCount W (k-1)^2) = cyclicEnergy W :=
    Fintype.sum_equiv (Equiv.subRight (1:ZMod q)) _ _ (fun _ => rfl)
  dsimp only [F] at hb
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hs,← cyclicEnergy] at hb
  have hh := (le_div_iff₀ hq).mp hb
  rw [div_mul_eq_mul_div] at hh
  have := (le_div_iff₀ (sq_pos_of_pos hq)).mp hh
  linarith only [show (additiveEnergy (gridSet q W)*(q:ℝ))*q^2 = (q:ℝ)^3*additiveEnergy (gridSet q W) by ring,this]

end Littlewood
