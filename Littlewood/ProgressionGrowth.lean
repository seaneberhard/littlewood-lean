module

public import Littlewood.Separation

@[expose] public section

/-! Polynomial growth of all positive sumsets of a thick progression, (2.1),
and a dilation with small relative boundary for Proposition 2.11. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood
namespace ThickProgression

private def CoveredBy (A S : Set Torus) (k : ℕ) : Prop :=
  ∃ F : Finset Torus, F.card ≤ k ∧ A ⊆ (F : Set Torus)+S

private theorem cover_add_sets {A B S T : Set Torus} {k j : ℕ}
    (hA : CoveredBy A S k) (hB : CoveredBy B T j) : CoveredBy (A+B) (S+T) (k*j) := by
  obtain ⟨F,hF,ha⟩ := hA
  obtain ⟨G,hG,hb⟩ := hB
  exact ⟨F+G,Finset.card_add_le.trans (Nat.mul_le_mul hF hG),by
    rw [Finset.coe_add,add_add_add_comm]; exact add_subset_add ha hb⟩

private theorem interval_cover {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (φ : R →+ Torus) (L : R) (n : ℕ) :
    CoveredBy ((n+1) • (φ '' Icc (-L) L)) (φ '' Icc (-L) L) (n+1) := by
  classical
  let window (m : ℕ) := φ '' Icc (-((m:R)*L)) ((m:R)*L)
  have contain (m : ℕ) : (m+1) • (φ '' Icc (-L) L) ⊆ window (m+1) := by
    induction m with
    | zero => simp [window]
    | succ m ih =>
      rw [succ_nsmul]
      rintro _ ⟨a,ha,_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨u,hu,rfl⟩ := ih ha
      refine ⟨u+v,⟨?_,?_⟩,map_add _ _ _⟩ <;> push_cast at * <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have boxes (m : ℕ) : CoveredBy (window (m+1)) (φ '' Icc (-L) L) (m+1) := by
    induction m with
    | zero => exact ⟨{0},by simp,by simp [window]⟩
    | succ m ih =>
      obtain ⟨F,hF,hcov⟩ := ih
      let b := ((m+1:ℕ):R)*L
      let G := F.image (fun a => a-φ L)
      refine ⟨insert (φ b) G,(Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans hF)),?_⟩
      rintro _ ⟨v,hv,rfl⟩
      have hab : -b-L ≤ v ∧ v ≤ b+L := by dsimp [b]; push_cast at *; constructor <;> linarith [hv.1,hv.2]
      by_cases split : v ≤ b-L
      · obtain ⟨a,ha,_,⟨w,hw,rfl⟩,h⟩ := hcov (show φ (v+L) ∈ window (m+1) from
          ⟨_,⟨by change -b ≤ v+L; linarith [hab.1],by change v+L ≤ b; linarith⟩,rfl⟩)
        refine ⟨a-φ L,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha),φ w,⟨w,hw,rfl⟩,?_⟩
        change a+φ w = φ (v+L) at h
        rw [map_add] at h
        change (a-φ L)+φ w = φ v; rw [sub_add_eq_add_sub, h,add_sub_cancel_right]
      · refine ⟨φ b,Finset.mem_insert_self ..,φ (v-b),⟨_,⟨by linarith,by linarith [hab.2]⟩,rfl⟩,?_⟩
        change φ b+φ (v-b) = φ v; rw [← map_add,add_sub_cancel]
  obtain ⟨F,hF,h⟩ := boxes n
  exact ⟨F,hF,(contain n).trans h⟩

private theorem steps_cover (s : List (Torus × ℕ)) (n : ℕ) :
    CoveredBy ((n+1) • (offsets s:Set Torus)) (offsets s:Set Torus) ((n+1)^s.length) := by
  induction s with
  | nil =>
    have h : ((offsets []):Set Torus) = 0 := by simp [offsets,Set.singleton_zero]
    exact ⟨{0},by simp,by rw [h,nsmul_zero]; simp⟩
  | cons p s ih =>
    obtain ⟨θ,L⟩ := p
    let φ : ℤ →+ Torus := {toFun := fun z => z • θ, map_zero' := zero_zsmul _,map_add' := fun a b => add_zsmul _ _ _}
    simpa [offsets,Finset.coe_add,Finset.coe_image,nsmul_add,pow_succ,mul_comm,φ] using
      cover_add_sets (interval_cover φ (L:ℤ) n) ih

theorem sumset_volume (Q : ThickProgression) {n : ℕ} (hn : 0 < n) :
    torusHaar.real (n • Q.carrier) ≤ (n:ℝ)^(Q.steps.length+1)*torusHaar.real Q.carrier := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let φ : ℝ →+ Torus :=
    { toFun := fun x => (x : Torus), map_zero' := AddCircle.coe_zero 1, map_add' := AddCircle.coe_add 1 }
  have hφ : (φ : ℝ → Torus) = fun x : ℝ => (x : Torus) := rfl
  obtain ⟨F,hF,hs⟩ := cover_add_sets (interval_cover φ Q.radius m) (steps_cover Q.steps m)
  apply (measureReal_mono (μ := torusHaar) (by simpa only [carrier,nsmul_add,hφ] using hs)).trans
  apply (finite_translates_volume F Q.carrier).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact_mod_cast hF.trans_eq (by rw [pow_succ,mul_comm])

theorem sumset_mono (Q : ThickProgression) {m n : ℕ} (h : m ≤ n) : m • Q.carrier ⊆ n • Q.carrier := by
  induction n,h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => rw [succ_nsmul]; exact fun x hx => ⟨x,ih hx,0,Q.zero_carrier,add_zero _⟩

theorem sumset_carrier_dilate (Q : ThickProgression) (n : ℕ) : (n+1) • Q.carrier = (Q.dilate n).carrier := by
  induction n with
  | zero => simp [dilate,classSum]
  | succ n ih => rw [succ_nsmul,ih,dilate_succ,add_comm]

theorem volume_pos (Q : ThickProgression) : 0 < torusHaar.real Q.carrier := by
  let U := (fun a : ℝ => (a:Torus)) '' Ioo (-Q.radius) Q.radius
  have hopen : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hu := hopen.measure_pos torusHaar ((nonempty_Ioo.mpr (neg_lt_self Q.radius_pos)).image _)
  have hs : U ⊆ Q.carrier := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨(a:Torus),⟨a,⟨ha.1.le,ha.2.le⟩,rfl⟩,0,offsets_zero Q.steps,add_zero _⟩
  exact (ENNReal.toReal_pos hu.ne' (measure_ne_top _ _)).trans_le (measureReal_mono hs)

/-- The upper dilation bound depends only on k and ε. -/
theorem small_growth_scale (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ Q : ThickProgression, Q.steps.length ≤ k → ∃ n : ℕ,
      0 < n ∧ n ≤ N ∧ torusHaar.real ((n+1) • Q.carrier) ≤ (1+ε)*torusHaar.real (n • Q.carrier) := by
  let r := 1+ε
  have hr : 1 < r := by dsimp [r]; linarith
  obtain ⟨N,hN,hp⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_const_div_const_pow_of_one_lt (k+1) hr).eventually_lt_const (show (0:ℝ) < r⁻¹ by positivity))).exists
  have hpow : (N:ℝ)^(k+1) < r^(N-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have rr := (zero_lt_one.trans hr).ne'
    have h := (div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) _)).mp hp
    rw [pow_succ r, mul_comm (r^j) r,← mul_assoc,inv_mul_cancel₀ rr,one_mul] at h
    simpa using h
  refine ⟨N,hN,?_⟩
  intro Q hQ
  classical
  apply Classical.byContradiction
  intro hn
  push_neg at hn
  let v (i : ℕ) := torusHaar.real (i • Q.carrier)
  have hrec (j : ℕ) (hj : j+1 ≤ N) : r^j*torusHaar.real Q.carrier ≤ v (j+1) := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      have hh := ih (by omega)
      have hg := (hn (j+1) (by omega) (by omega)).le
      calc
        _ = r*(r^j*torusHaar.real Q.carrier) := by ring
        _ ≤ r*v (j+1) := mul_le_mul_of_nonneg_left hh (zero_lt_one.trans hr).le
        _ ≤ _ := hg
  have hh := hrec (N-1) (by omega)
  rw [show N-1+1=N by omega] at hh
  have hu := Q.sumset_volume hN
  have hle := (mul_le_mul_iff_left₀ Q.volume_pos).mp (hh.trans hu)
  exact (not_le_of_gt hpow) (hle.trans (pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N) (by omega)))

end ThickProgression
end Littlewood
