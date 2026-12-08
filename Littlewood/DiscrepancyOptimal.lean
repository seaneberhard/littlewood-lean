module

public import Littlewood.ColourDiscrepancy

@[expose] public section

/-! The optimality assertion in Proposition 3.23, using Roth's classical
progression discrepancy bound. -/
noncomputable section
open Filter Finset Real
namespace Littlewood

def IsSignColouring (N : ℕ) (χ : ℤ → ℤ) : Prop := ∀ x ∈ interval N, |χ x|=1

def RothDiscrepancy : Prop :=
  ∃ a : ℝ,0<a ∧ ∀ (N : ℕ),1 ≤ N → ∀ χ : ℤ → ℤ, IsSignColouring N χ →
    ∃ p : AP,p.points ⊆ interval N ∧ a*(N:ℝ)^(1/4:ℝ) ≤ |((∑ x ∈ p.points,χ x:ℤ):ℝ)|

/-- For all sufficiently large N, every colouring violates every prescribed
smaller-power discrepancy bound on a Fourier-admissible arithmetic progression. -/
theorem small_norm_discrepancy_optimal (roth : RothDiscrepancy) {K α : ℝ}
    (hK : sharpConstant < K) (hα : α < 1/4) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ χ : ℤ → ℤ,IsSignColouring N χ →
      ∃ p : AP,p.points ⊆ interval N ∧ p.points.Nonempty ∧
        fourierL1 p.points ≤ K*log p.points.card ∧ M*(N:ℝ)^α < |((∑ x ∈ p.points,χ x:ℤ):ℝ)| := by
  obtain ⟨a,ha,roth⟩ := roth
  let B := sharpConstant*(1+log 2)+6
  let T := exp (B/(K-sharpConstant))
  have pow (β : ℝ) (hp : 0 < β) (b : ℝ) : ∀ᶠ n : ℕ in atTop,b < (n:ℝ)^β :=
    ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop b)
  filter_upwards [eventually_ge_atTop (1:ℕ),pow (1/4) (by norm_num) (T/a),
    pow (1/4-α) (sub_pos.mpr hα) (M/a)] with N hN large larger
  intro χ hc
  obtain ⟨p,hsub,hp⟩ := roth N hN χ hc
  have cap : |((∑ x ∈ p.points,χ x:ℤ):ℝ)| ≤ p.length := by
    have e : |∑ x ∈ p.points,χ x| ≤ (p.length:ℤ) := calc
      _ ≤ ∑ x ∈ p.points, |χ x| := abs_sum_le_sum_abs .. 
      _ = ∑ _x ∈ p.points,(1:ℤ) := sum_congr rfl (fun x hx => hc x (hsub hx))
      _ = _ := by simp [AP.card_points]
    exact_mod_cast e
  have len : T < p.length := (by simpa only [mul_comm a] using (div_lt_iff₀ ha).mp large : T < a*(N:ℝ)^(1/4:ℝ)).trans_le (hp.trans cap)
  have hl : (0:ℝ)<p.length := (exp_pos _).trans len
  have hlen : 0 < p.length := by exact_mod_cast hl
  refine ⟨p,hsub,card_pos.mp (p.card_points ▸ hlen),?_,?_⟩
  · have up := (abs_le.mp (progression_log_asymptotic p hlen)).2
    have logcap := (div_lt_iff₀ (sub_pos.mpr hK)).mp ((lt_log_iff_exp_lt hl).mpr len)
    change fourierL1 p.points-sharpConstant*log p.length ≤ B at up
    rw [p.card_points]; linarith only [up,logcap]
  · have n : (0:ℝ)<N := by exact_mod_cast hN
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp larger) (rpow_pos_of_pos n α)
    calc
      _ < (N:ℝ)^(1/4-α)*a*(N:ℝ)^α := h
      _ = a*((N:ℝ)^(1/4-α)*(N:ℝ)^α) := by ring
      _ = a*(N:ℝ)^(1/4:ℝ) := by rw [← rpow_add n,sub_add_cancel]
      _ ≤ _ := hp

end Littlewood
