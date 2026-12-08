module

public import Littlewood.NormalizePeriods
public import Littlewood.PeriodLifts
public import Littlewood.APGeometry

@[expose] public section

/-! Lemma 2.19(i): a large support forces a dense one-dimensional set of
periods, with a bounded signed representation of short lattice multiples. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

theorem large_support_periods {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) :
    ∃ (C K : ℝ) (k : ℕ), 0 < C ∧ 0 < K ∧ ∀ (t : ℝ), 1 ≤ t → 2 ≤ c*t →
    ∀ (v : ℤ → ℤ) (U S : Finset ℤ), (∀ j, j ∈ U ↔ v j ≠ 0) → c*t ≤ S.card → C*t < U.card →
    (∀ s ∈ S, (∑ n ∈ U ∪ U.image (·+s), ((difference s v n:ℤ):ℝ)^2) ≤ Λ*t) →
    ∃ P : AP, S ⊆ P.points ∧ (P.length:ℝ) ≤ K*t ∧
      ∀ z : ℤ, |(z:ℝ)| ≤ t → z*P.step ∈ k • (S-S) := by
  let j := ⌈32*Λ/c⌉₊
  let k := 3*j
  let u := ⌈2/c⌉₊
  let C := 8*((k:ℝ)+1)*Λ
  refine ⟨C,16*Λ+1,2*k+u,by dsimp [C]; positivity,by positivity,?_⟩
  intro t ht1 hct v U S hv hsc hlarge hper
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have htΛ : 0 < Λ*t := mul_pos hΛ ht
  have hu : U.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < U.card by apply lt_trans _ hlarge; dsimp [C]; positivity))
  have hs : 1 < S.card := by exact_mod_cast (show (1:ℝ) < S.card by linarith)
  obtain ⟨a,l,M,E,hl,hM,h0,hmax,hE,hS,hcard,hgen⟩ := normalize_periods S hs
  haveI : NeZero M := ⟨hM.ne'⟩
  let b := ⌊(U.card:ℝ)/(4*(Λ*t))⌋₊
  have hfloor := Nat.floor_le (div_nonneg (Nat.cast_nonneg U.card) (by positivity : 0 ≤ 4*(Λ*t)))
  have hfloor' := Nat.lt_floor_add_one ((U.card:ℝ)/(4*(Λ*t)))
  have hb : (b:ℝ)*(4*(Λ*t)) ≤ U.card := (le_div_iff₀ (by positivity)).mp hfloor
  have hb' : (U.card:ℝ) < ((b:ℝ)+1)*(4*(Λ*t)) := (div_lt_iff₀ (by positivity)).mp hfloor'
  have hkb : 2*k ≤ b := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [C] at hlarge; push_cast; nlinarith only [hlarge,htΛ]
  have hkb' : k ≤ b := by omega
  let d := b-k+1
  have hd : (d:ℝ) = (b:ℝ)-k+1 := by simp [d,Nat.cast_sub hkb']
  have hratio : (b:ℝ)+1 ≤ 2*d := by
    have hh : 2*(k:ℝ) ≤ b := by exact_mod_cast hkb
    rw [hd]; linarith
  have hdpos : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hsum := large_support_sumset_bound U S hv hper b (by linarith only [hb]) hu
  have hscale : Function.Injective (AddMonoidHom.mulRight (l:ℤ) : ℤ → ℤ) :=
    fun _ _ h => mul_right_cancel₀ (by exact_mod_cast hl.ne') h
  rw [scaled_difference_sumset hS b,card_image_of_injective _ hscale] at hsum
  let R := reducePeriods M E
  have hcR : c*t/2 ≤ R.card := by
    have hh : (E.card:ℝ) ≤ (R.card:ℝ)+1 := by exact_mod_cast reduced_period_count hE
    rw [hcard] at hh; linarith
  have hjc : 32*Λ ≤ (j:ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hR : 16*(Λ*t) ≤ (j:ℝ)*R.card := by
    nlinarith only [mul_le_mul_of_nonneg_left hcR (Nat.cast_nonneg j),mul_le_mul_of_nonneg_right hjc ht.le]
  have hsmall : (b • (E-E)).card < (1+j*R.card)*d := by
    have hs' : ((b • (E-E)).card:ℝ) ≤ 2*U.card := by exact_mod_cast hsum
    have H := mul_le_mul_of_nonneg_right hR hdpos.le
    have H' := mul_le_mul_of_nonneg_right hratio (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) htΛ.le)
    exact_mod_cast (show ((b • (E-E)).card:ℝ) < (1+(j:ℝ)*R.card)*(d:ℝ) by nlinarith only [hs',hb',H,H',hdpos])
  obtain ⟨hall,hMcard⟩ := normalized_period_diameter M E h0 hmax hgen hkb' hsmall
  have hMb : (M:ℝ) ≤ 16*(Λ*t) := by
    have H : (M:ℝ)*d ≤ 2*U.card := by exact_mod_cast hMcard.trans hsum
    apply (le_of_mul_le_mul_right _ hdpos)
    nlinarith only [H,hb',mul_le_mul_of_nonneg_right hratio (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) htΛ.le)]
  have hRM : (R.card:ℝ) ≤ M := by exact_mod_cast (show R.card ≤ M by simpa only [ZMod.card] using R.card_le_univ)
  let P : AP := ⟨a,l,hl,M+1⟩
  refine ⟨P,?_,?_,?_⟩
  · intro s hs'
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hS ▸ hs')
    have r := mem_Icc.mp (hE he)
    apply mem_image.mpr; refine ⟨e.toNat,mem_range.mpr (by dsimp [P]; omega),?_⟩
    change a+(e.toNat:ℤ)*l = _; rw [Int.toNat_of_nonneg r.1]
  · change ((M+1:ℕ):ℝ) ≤ _; push_cast; linarith only [hMb,ht1]
  · intro z hz
    have huc : 2 ≤ (u:ℝ)*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
    have hbound : |z| ≤ (u:ℤ)*M := by
      have hZ : |(z:ℝ)| ≤ (u:ℝ)*M := by
        nlinarith only [hz,mul_le_mul_of_nonneg_right huc ht.le,mul_le_mul_of_nonneg_left (hcR.trans hRM) (Nat.cast_nonneg u)]
      exact_mod_cast hZ
    rw [scaled_difference_sumset hS]
    exact mem_image.mpr ⟨z,normalized_period_lifts hM E h0 hmax hE hall z hbound,rfl⟩

end Littlewood
