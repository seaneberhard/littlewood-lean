module

public import Littlewood.PeriodQuotient

@[expose] public section

/-! Lift a short word from the cyclic quotient and correct its residue
by a bounded number of copies of either endpoint difference. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

theorem scaled_difference_sumset {S E : Finset ℤ} {a l : ℤ} (hS : S = E.image (fun e => a+e*l)) (k : ℕ) :
    k • (S-S) = (k • (E-E)).image (AddMonoidHom.mulRight l) := by
  rw [Finset.image_nsmul]; congr 1; rw [hS]; ext x; constructor
  · intro hx; obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs; obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨y-z,sub_mem_sub hy hz,by change (y-z)*l = _; ring⟩
  · intro hx; obtain ⟨w,hw,rfl⟩ := mem_image.mp hx; obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hw
    exact mem_sub.mpr ⟨_,mem_image_of_mem _ hy,_,mem_image_of_mem _ hz,by change a+y*l-(a+z*l) = (y-z)*l; ring⟩

theorem normalized_period_lifts {M k C : ℕ} [NeZero M] (hM : 0 < M) (E : Finset ℤ) (h0 : 0 ∈ E) (hmax : (M:ℤ) ∈ E)
    (hr : E ⊆ Icc 0 (M:ℤ)) (hall : k • (reducePeriods M E-reducePeriods M E) = univ)
    (z : ℤ) (hz : |z| ≤ (C:ℤ)*M) : z ∈ (2*k+C) • (E-E) := by
  let D := E-E
  have hD : 0 ∈ D := mem_sub.mpr ⟨0,h0,0,h0,sub_zero _⟩
  have HM : (M:ℤ) ∈ D := by exact mem_sub.mpr ⟨_,hmax,0,h0,sub_zero _⟩
  have Hneg : -(M:ℤ) ∈ D := by exact mem_sub.mpr ⟨0,h0,_,hmax,zero_sub _⟩
  have rad (n : ℕ) : ∀ x ∈ n • D, |x| ≤ (n:ℤ)*M := by
    induction n with
    | zero => intro x hx; have : x = 0 := by simpa using hx
              simp [this]
    | succ n ih =>
      rw [succ_nsmul]; intro x hx; obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hx
      obtain ⟨e,he,f,hf,rfl⟩ := mem_sub.mp hw
      have er := mem_Icc.mp (hr he); have fr := mem_Icc.mp (hr hf)
      have h : |e-f| ≤ (M:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
      apply (abs_add_le ..).trans; push_cast; linarith only [ih u hu,h]
  have hmem : (z:ZMod M) ∈ reducePeriods M (k • D) := by rw [show D = E-E from rfl,reduce_iterates,hall]; simp
  obtain ⟨w,hw,hwz⟩ := mem_image.mp hmem
  obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w z M).mp hwz
  have hi' : |i| ≤ (k:ℤ)+C := by
    apply (mul_le_mul_iff_right₀ (show 0 < (M:ℤ) by exact_mod_cast hM)).mp
    have he : (M:ℤ)*|i| = |z-w| := by rw [hi,abs_mul,abs_of_nonneg (Int.natCast_nonneg M)]
    rw [he]; apply (abs_sub _ _).trans; linarith only [hz,rad k w hw]
  have hfix : (M:ℤ)*i ∈ i.natAbs • D := by
    rcases le_or_gt 0 i with h|h
    · convert (nsmul_mem_nsmul (n := i.natAbs) HM) using 1; rw [nsmul_eq_mul,Int.natCast_natAbs,abs_of_nonneg h]; ring
    · convert (nsmul_mem_nsmul (n := i.natAbs) Hneg) using 1; rw [nsmul_eq_mul,Int.natCast_natAbs,abs_of_neg h]; ring
  have hiN : i.natAbs ≤ k+C := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using hi' : (i.natAbs:ℤ) ≤ (k:ℤ)+(C:ℤ))
  apply nsmul_subset_nsmul_right hD (by omega : k+i.natAbs ≤ 2*k+C)
  rw [add_nsmul]; have H := add_mem_add hw hfix
  rwa [← hi,add_sub_cancel] at H

end Littlewood
