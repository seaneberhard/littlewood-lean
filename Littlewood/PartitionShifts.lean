module

public import Littlewood.LightPairs

@[expose] public section

/-! Selection of the shifts of Lemma 3.12 for the actual class functions. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Pointwise Topology
namespace Littlewood.ReconstructionPartition
variable {A : ℕ → Finset ℤ} {t : ℕ → ℝ} {B l cap : ℝ} (D : ReconstructionPartition A t B l cap)

/-- At every sufficiently large index, a single shift tuple works
for all light pairs and all cutoffs, at any prescribed tolerance. -/
theorem simultaneous_light_shifts (hl : 1 < l) (hB : 0 < B) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ U : ProgressionSum, U.length ≤ C → (C:ℝ)*t n < errorEnergy (A n) U)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ h : Fin D.heavy.card → ℤ,
      t (D.σ n) < diffEnergy (A (D.σ n)) (List.ofFn h) ∧
      dampedEnergy (fun i => D.piece n (D.heavyIndex i)) h ≤ t (D.σ n)/l^2 ∧
      ∀ a ∈ D.lightIndices D.heavy.card, ∀ b ∈ D.lightIndices D.heavy.card, a ≠ b →
        mixedMass (D.lightVector n a h) (D.lightVector n b h) ≤ e*t (D.σ n) ∧
        prefixPeak (D.lightVector n a h) (D.lightVector n b h) ≤ e*(t (D.σ n))^2 := by
  classical
  let E := 40*B*l^3*Real.log l
  have hlp : 0 < l := by linarith
  have hlog := Real.log_pos hl
  have hE : 0 < E := by dsimp [E]; positivity
  let F := (4:ℝ)^(D.heavy.card-1)
  have hF : 0 < F := by positivity
  let ε := 1/(8*F*E*l^2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨j,m,p,hm,hp,ha,hw,_⟩ := D.heavy_laws ht htop hbad hε
  let L := D.lightIndices D.heavy.card
  let I := (L ×ˢ L).filter (fun r => r.1 ≠ r.2)
  let δ := e/(8*((I.card:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have cost : 8*(I.card:ℝ)*δ ≤ e := by
    rw [show 8*(I.card:ℝ)*δ = (8*(I.card:ℝ)*e)/(8*((I.card:ℝ)+1)) by dsimp [δ]; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [he]
  have decay := I.eventually_all.mpr fun r hr => by
    obtain ⟨hL,hne⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := mem_product.mp hL
    exact D.light_pair_decay (j := j) D.heavyIndex D.heavyIndex_mem p m
      (fun n i => ⟨(hm n i).1,by have hh := (hm n i).2; omega⟩) hp hl hB ht htop hδ r.1 r.2 h₁ h₂ hne
  filter_upwards [hw,decay] with n hn hc
  let s := t (D.σ n)
  have hs : 0 < s := ht _
  have damp : (4^(D.heavy.card-1)*(2*ε))*(∑ i, ∫ x, ‖D.piece n (D.heavyIndex i) x‖^2 ∂torusHaar) ≤ (s/l^2)/4 := by
    apply (mul_le_mul_of_nonneg_left (D.heavy_energy n) (by positivity)).trans_eq
    change F*(2*(1/(8*F*E*l^2)))*(E*s) = _
    field_simp
    ring
  have bd (a b : Fin D.k × Finset (Fin D.heavy.card)) (h : Fin D.heavy.card → ℤ) :
      ‖D.lightVector n a h‖^2*‖D.lightVector n b h‖^2 ≤ (E*s)^2 := by
    rw [lightVector,lightVector,subsetVector,subsetVector,shiftedVector_energy,shiftedVector_energy,pow_two (E*s)]
    exact mul_le_mul (D.piece_energy n a.1) (D.piece_energy n b.1) (integral_nonneg fun _ => sq_nonneg _) (mul_pos hE hs).le
  obtain ⟨h,hw',hd,hh⟩ := simultaneous_pair_selection I (A (D.σ n)) (p n) (fun i => D.piece n (D.heavyIndex i)) _
    (fun i => D.piece_L2 _ _) (fun i => D.piece_support _ _) hs (by positivity : 0 ≤ s/l^2) hδ.le
    (ha n) damp hn.le (fun r => D.lightVector n r.1) (fun r => D.lightVector n r.2)
    (fun r _ => ⟨_,bd r.1 r.2⟩) (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
  refine ⟨h,hw',hd,fun a ha b hb hab => ?_⟩
  have pair := hh (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩)
  exact ⟨pair.1.trans (mul_le_mul_of_nonneg_right cost hs.le),pair.2.trans (mul_le_mul_of_nonneg_right cost (sq_nonneg _))⟩

/-- A diagonal choice for all sufficiently large indices of the original
sequence. Both normalized correlation bounds tend to zero for the same
tuples that retain integer energy and damp the heavy pieces. -/
theorem vanishing_light_shifts (hl : 1 < l) (hB : 0 < B) (ht : ∀ n, 0 < t n) (htop : Tendsto t atTop atTop)
    (hbad : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ U : ProgressionSum, U.length ≤ C → (C:ℝ)*t n < errorEnergy (A n) U) :
    ∃ (h : ℕ → Fin D.heavy.card → ℤ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, t (D.σ n) < diffEnergy (A (D.σ n)) (List.ofFn (h n)) ∧
        dampedEnergy (fun i => D.piece n (D.heavyIndex i)) (h n) ≤ t (D.σ n)/l^2 ∧
        ∀ a ∈ D.lightIndices D.heavy.card, ∀ b ∈ D.lightIndices D.heavy.card, a ≠ b →
          mixedMass (D.lightVector n a (h n)) (D.lightVector n b (h n)) ≤ e n*t (D.σ n) ∧
          prefixPeak (D.lightVector n a (h n)) (D.lightVector n b (h n)) ≤ e n*(t (D.σ n))^2 := by
  classical
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  let Good (n j : ℕ) (h : Fin D.heavy.card → ℤ) :=
    t (D.σ n) < diffEnergy (A (D.σ n)) (List.ofFn h) ∧
    dampedEnergy (fun i => D.piece n (D.heavyIndex i)) h ≤ t (D.σ n)/l^2 ∧
    ∀ a ∈ D.lightIndices D.heavy.card, ∀ b ∈ D.lightIndices D.heavy.card, a ≠ b →
      mixedMass (D.lightVector n a h) (D.lightVector n b h) ≤ δ j*t (D.σ n) ∧
      prefixPeak (D.lightVector n a h) (D.lightVector n b h) ≤ δ j*(t (D.σ n))^2
  have thresholds (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ h, Good n j h :=
    eventually_atTop.mp (D.simultaneous_light_shifts hl hB ht htop hbad (by dsimp [δ]; positivity : 0 < δ j))
  choose N hN using thresholds
  let r (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have hr : Tendsto r atTop atTop := tendsto_atTop.mpr fun j =>
    (eventually_ge_atTop (max j (N j))).mono fun n hn =>
      Nat.le_findGreatest ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)
  have valid (n : ℕ) (hn : N 0 ≤ n) : N (r n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  let h (n : ℕ) := if hn : N 0 ≤ n then (hN (r n) n (valid n hn)).choose else 0
  refine ⟨h,δ ∘ r,tendsto_one_div_add_atTop_nhds_zero_nat.comp hr,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  simpa only [h,dif_pos hn,Function.comp_apply] using (hN (r n) n (valid n hn)).choose_spec

end Littlewood.ReconstructionPartition
