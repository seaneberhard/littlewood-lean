module

public import Littlewood.SignedCorrelations
public import Littlewood.ReconstructionConstants

@[expose] public section

/-! The single-scale reconstruction contradiction and the two inverse
Littlewood formulations, with prime-cyclic Green–Ruzsa as sole input. -/
noncomputable section
open MeasureTheory Finset Filter Real
open scoped InnerProductSpace Topology
namespace Littlewood

/-- Theorem 3.1 for the exponential sum of a finite set. The named
external input is Green–Ruzsa in prime cyclic groups. -/
theorem reconstruction_of_greenRuzsa (gr : PrimeGreenRuzsa) : OneScaleReconstruction := by
  classical
  by_contra hfail
  obtain ⟨B,hB,windows⟩ := counterexample_windows gr hfail
  have hBp : 0 < B := by linarith
  let P := ⌈2560*Real.pi*B⌉₊
  let J := 1 + (2*((28*((2:ℝ)^P)^2+72)*B)+2*(P:ℝ)) + 2*(4:ℝ)^P
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [show 0 ≤ 2*((28*((2:ℝ)^P)^2+72)*B)+2*(P:ℝ) by positivity,show 0 ≤ 2*(4:ℝ)^P by positivity]
  let C := 16*(J+1)
  let K := (2:ℝ)^P*(40*B)
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨l,hl,hlarge,hbudget⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (4*J+2)).and (eventually_heavy_budget hC hK))).exists
  have hlp : 0 < l := by linarith
  have hlog := Real.log_pos (by linarith : 1 < l)
  let E := 40*B*l^3*Real.log l
  have hE : 0 < E := by dsimp [E]; positivity
  let cap := 1/((2:ℝ)^(2*P)*E*l^4)
  obtain ⟨A,t,D,h,e,ht,htop,he,hwin⟩ := windows l hl cap (by dsimp [cap]; positivity)
  let p := D.heavy.card
  have hp : p ≤ P := by exact_mod_cast D.heavy_card.trans (Nat.le_ceil (2560*Real.pi*B))
  have h2 : (2:ℝ)^p ≤ 2^P := pow_le_pow_right₀ (by norm_num) hp
  have h4 : (4:ℝ)^p ≤ 4^P := pow_le_pow_right₀ (by norm_num) hp
  have hrJ : 2*((28*((2:ℝ)^p)^2+72)*B)+2*p ≤ J := by
    dsimp only [J]; nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) hBp.le,
      (show (p:ℝ) ≤ P by exact_mod_cast hp),pow_nonneg (by norm_num : (0:ℝ) ≤ 4) P]
  have hzJ : 2*(4:ℝ)^p ≤ J := by
    dsimp [J]; nlinarith only [h4,mul_nonneg (by positivity : 0 ≤ 28*((2:ℝ)^P)^2+72) hBp.le,(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
  have hvJ := residual_scale_budget hp hE D.κ_pos.le hlp D.κ_le
  let I := D.lightIndices p
  have hrem := D.signed_remainder_bound p (by linarith) hBp ht htop (by positivity : 0 < 1/l^2)
  have htime := (htop.comp D.mono.tendsto_atTop).eventually hbudget
  obtain ⟨n,hwin',hrem',htime',hcorr⟩ := (hwin.and (hrem.and (htime.and
    (light_correlation_budget I.card hlp he)))).exists
  obtain ⟨m,X,hX,_,hlo,hhi,hcard,hfit,hdamp,hz,hpairs⟩ := hwin'
  let s := t (D.σ n)
  have hs : 0 < s := ht _
  let H := List.ofFn (h n)
  let w := differences H (indicator (A (D.σ n)))
  let f (a : Fin D.k × Finset (Fin p)) := D.signedPiece n a (h n)
  let hf (a) : MemLp (f a) 2 torusHaar := D.signed_L2 n a (h n)
  let res := dampedRemainder (List.ofFn (D.Q n)) (D.Y n) H
  let z := prefixSpectrum res (dampedRemainder_memLp (D.memLp n) _ _) m
  let α := C*s/l^2
  have hα : 0 ≤ α := div_nonneg (mul_nonneg hC hs.le) (sq_nonneg _)
  have hαc : α*l^2 ≤ C*s := (div_mul_cancel₀ _ (by positivity)).le
  have hscale := final_class_parameters hJ hl hlarge hs I.card X.card (hcorr s hs X.card hcard).1 (hcorr s hs X.card hcard).2
  have hL : (∑ a ∈ I, ∫ x, ‖f a x‖ ∂torusHaar) ≤ K*log l := by
    apply (D.signed_mass_sum n (h n)).trans
    calc
      (2:ℝ)^p*(40*B*log l) ≤ (2:ℝ)^P*(40*B*log l) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by dsimp [K]; ring
  have hZ : (∑ j ∈ X, ‖z j‖^2) ≤ J*s/l^4 := by
    have eq (j : ℤ) (hj : j ∈ X) : z j = fourierCoeff res j := if_pos ((hX j).mp hj).1
    rw [sum_congr rfl fun j hj => congrArg (fun v : ℂ => ‖v‖^2) (eq j hj)]
    exact hz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzJ hs.le) (by positivity))
  have hR : ‖(∑ a ∈ I, prefixSpectrum (f a) (hf a) m)+z-maskVector X (fun j => (w j:ℂ))‖^2 ≤ J*s/l^2 := by
    apply (D.signed_prefix_fit n (h n) m X hX hfit hdamp).trans
    calc
      _ = (2*((28*((2:ℝ)^p)^2+72)*B)+2*p)*s/l^2 := by dsimp only [s,p]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrJ hs.le) (sq_nonneg _)
  have hV (a) : ‖⟪prefixSpectrum (f a) (hf a) m,z⟫_ℂ‖ ≤ 2*s/l^2 := by
    apply (hrem' a (h n) m).trans
    apply (mul_le_mul_of_nonneg_right (add_le_add_left hvJ (1/l^2)) hs.le).trans_eq
    ring
  have hsmall : 4*α+128*l*(1+α)*(K*log l) < s := htime' α α (K*log l) hα hαc hαc le_rfl
  obtain ⟨a,ha,hheavy⟩ := heavy_class_selection I X w m f hf z (by linarith : 1 ≤ l) (fun j hj => ((hX j).mp hj).1)
    (sqrt_nonneg (e n*s^2)) hα hhi hlo.le hL
    (fun a ha b hb hne => (D.signed_mixed_le n a b (h n) X).trans (hpairs _ ha _ hb hne).1) hZ
    (fun a ha b hb hne => Real.le_sqrt_of_sq_le ((D.signed_pair_le n a b (h n) m).trans (hpairs _ ha _ hb hne).2))
    (fun a _ => hV a) hR hscale.1 hscale.2.1 hscale.2.2 hsmall
  have hnot := (mem_filter.mp ha).2.2
  apply hnot
  apply (D.heavy_iff n a.1).mpr
  simpa only [f,D.norm_signedPiece] using hheavy

/-- The power-saving inverse Littlewood theorem, Theorem 3.15. -/
theorem powerInverse_of_greenRuzsa (gr : PrimeGreenRuzsa) : PowerInverse :=
  powerInverse_of_reconstruction (reconstruction_of_greenRuzsa gr)

/-- Theorem 3.15 with the exceptional count, squared error, number of
terms and individual progression lengths all displayed. -/
theorem inverse_power_bound (gr : PrimeGreenRuzsa) (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ A : Finset ℤ, A.Nonempty → fourierL1 A ≤ K*Real.log A.card →
      ∃ U : ProgressionSum, U.length ≤ m ∧ (∀ u ∈ U, u.progression.length ≤ A.card) ∧
        ((exceptions A U).card:ℤ) ≤ errorEnergy A U ∧ (errorEnergy A U:ℝ) ≤ (A.card:ℝ)^η := by
  obtain ⟨m,hm⟩ := powerInverse_of_greenRuzsa gr K hK η hη hη₁
  refine ⟨max 1 m,le_max_left ..,?_⟩
  intro A hA hL
  obtain ⟨U,hlen,herr⟩ := hm A hA hL
  exact ⟨U,hlen.1.trans (le_max_right ..),hlen.2,exception_count_le_energy A U,herr⟩

/-- Conjecture 1.2, with the number of terms fixed before the allowable error. -/
theorem inverseLittlewood_of_greenRuzsa (gr : PrimeGreenRuzsa) : InverseLittleO :=
  inverseLittlewood_of_reconstruction (reconstruction_of_greenRuzsa gr)

theorem strongLittlewood_of_greenRuzsa (gr : PrimeGreenRuzsa) (hlower : ProgressionLower) : StrongAsymptotic :=
  strongLittlewood_of_reconstruction (reconstruction_of_greenRuzsa gr) hlower

end Littlewood
