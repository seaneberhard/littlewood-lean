module

public import Littlewood.Doubling

@[expose] public section

/-! The class relation of Lemmas 3.8–3.9, with the limit in [0,∞]. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace Littlewood

private theorem finite_limit_iff_bound {f : ℕ → ℝ} {v : ENNReal}
    (h : Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 v)) :
    v ≠ ⊤ ↔ ∃ C : ℝ, ∀ᶠ n in atTop, f n ≤ C := by
  constructor
  · intro hv
    obtain ⟨a,hva,ha⟩ := exists_between (lt_top_iff_ne_top.mpr hv)
    exact ⟨a.toReal,(h.eventually_lt_const hva).mono fun n hn =>
      (ENNReal.ofReal_le_iff_le_toReal ha.ne).mp hn.le⟩
  · rintro ⟨c,hc⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto h (hc.mono fun _ hn => ENNReal.ofReal_le_ofReal hn))

/-- For controlled thick progressions with rescaled volumes bounded below,
the rescaled pair volumes have simultaneous limits along a subsequence, and
finiteness of the pair limit is an equivalence relation. -/
theorem finite_volume_classes {ι : Type*} [Countable ι] (Q : ℕ → ι → ThickProgression)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) {c : ℝ} (hc : 0 < c)
    (hcontrol : ∀ i, ∃ J : ℕ, ∀ n, (Q n i).controlled J (t n))
    (hlower : ∀ i n, c ≤ t n*torusHaar.real (Q n i).carrier) :
    ∃ (σ : ℕ → ℕ) (v : ι × ι → ENNReal), StrictMono σ ∧
      (∀ i j, Tendsto (fun n => ENNReal.ofReal (t (σ n))*torusHaar ((Q (σ n) i).carrier+(Q (σ n) j).carrier))
        atTop (𝓝 (v (i,j)))) ∧ Equivalence (fun i j => v (i,j) ≠ ⊤) := by
  obtain ⟨σ,v,hσ,hv⟩ := class_volume_subsequence t (fun n i => (Q n i).carrier)
  let s := t ∘ σ
  let P (i : ι) (n : ℕ) := (Q (σ n) i).carrier
  have key (i j : ι) : v (i,j) ≠ ⊤ ↔ ∃ C : ℝ, ∀ᶠ n in atTop, s n*torusHaar.real (P i n+P j n) ≤ C := by
    apply finite_limit_iff_bound
    simpa only [s,P,Function.comp_apply,ENNReal.ofReal_mul (ht _),measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top torusHaar _)] using hv i j
  refine ⟨σ,v,hσ,hv,⟨?_,?_,?_⟩⟩
  · intro i
    obtain ⟨J,hJ⟩ := hcontrol i
    refine (key i i).mpr ⟨(2:ℝ)^(J+1)*J,Filter.Eventually.of_forall fun n => ?_⟩
    have hk := hJ (σ n)
    have hd := (Q (σ n) i).doubling
    have hs := mul_le_mul_of_nonneg_left hd (ht (σ n))
    have hpow : (2:ℝ)^((Q (σ n) i).steps.length+1) ≤ 2^(J+1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk.1 1)
    calc
      _ ≤ _ := hs
      _ = 2^((Q (σ n) i).steps.length+1)*(t (σ n)*torusHaar.real (Q (σ n) i).carrier) := by ring
      _ ≤ _ := mul_le_mul hpow hk.2 (mul_nonneg (ht _) measureReal_nonneg) (by positivity)
  · intro i j hij
    obtain ⟨C,hC⟩ := (key i j).mp hij
    exact (key j i).mpr ⟨C,by simpa only [add_comm (P j _) (P i _)] using hC⟩
  · intro i j k hij hjk
    obtain ⟨a,ha⟩ := (key i j).mp hij
    obtain ⟨b,hb⟩ := (key j k).mp hjk
    refine (key i k).mpr ⟨a*b/c,?_⟩
    have rr := scaled_triangle_trans s (P i) (P k) (P j) (a := a) (b := b) hc
      (fun n => ⟨(Q _ _).compact_carrier,(Q _ _).compact_carrier,(Q _ _).compact_carrier⟩)
      (fun n => ht (σ n)) (Filter.Eventually.of_forall fun n => hlower j (σ n))
    simp only [P,ThickProgression.sub_carriers] at rr
    exact rr ha hb

end Littlewood
