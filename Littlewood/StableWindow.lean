module

public import Littlewood.GridArcWindow
public import Littlewood.StableScale

@[expose] public section

/-! Lemma 2.25. The second logarithm measures squared distance from a
signed or alternating progression. Its coefficient is independent of the
number, lengths, positions and common step of the progressions. -/
noncomputable section
open Finset Real MeasureTheory Set
namespace Littlewood

theorem clippedLog_le {x B : ℝ} (hx : 0 ≤ x) (hB : 1 ≤ B) (h : x ≤ B) :
    max 0 (log x) ≤ log B := by
  apply max_le (log_nonneg hB)
  rcases hx.eq_or_lt with e|p
  · rw [← e,log_zero]; exact log_nonneg hB
  exact log_le_log p h

private theorem bonus_window {a b k n r t : ℝ} (hk : 0 ≤ k) (hn : 0 < n) (hr : 0 ≤ r) (ht : 0 < t)
    (hab : a ≤ b) (ha : a=(2*k+1)/n) (hb : b=1/(4*t)) (support : r ≤ k^2*n) :
    ∃ m : ℝ,a ≤ m ∧ m ≤ b ∧ (∀ y ∈ Ioc m b,32*k^3/y < r) ∧
      max 0 (log (r/t)) ≤ log (4*(32*(k+1)^3))+log (b/m) := by
  let U := 32*(k+1)^3
  have hU : 0 < U := by dsimp [U]; positivity
  have h4 : 1 ≤ 4*U := by dsimp [U]; nlinarith only [hk,sq_nonneg k,pow_nonneg hk 3]
  have hb₀ : 0<b := by rw [hb]; positivity
  by_cases small : r/t ≤ 4*U
  · refine ⟨b,hab,le_rfl,fun y hy => ((not_le_of_gt hy.1) hy.2).elim,?_⟩
    rw [div_self hb₀.ne',log_one,add_zero]; exact clippedLog_le (div_nonneg hr ht.le) h4 small
  have big := lt_of_not_ge small
  have rp := (div_pos_iff_of_pos_right ht).mp ((by positivity : 0 < 4*U).trans big)
  let m := U/r
  have mp : 0 < m := div_pos hU rp
  have hratio : b/m=(r/t)/(4*U) := by dsimp [m]; rw [hb]; field_simp [hU.ne',rp.ne',ht.ne']; ring
  have mb := (one_le_div mp).mp (by rw [hratio]; exact (one_le_div (by positivity)).mpr big.le)
  have am : a ≤ m := by
    rw [ha]; apply (div_le_div_iff₀ hn rp).mpr
    have hk' : 0 ≤ 2*k+1 := by positivity
    have num : (2*k+1)*k^2 ≤ U := by dsimp only [U]; nlinarith only [hk,sq_nonneg k,pow_nonneg hk 3]
    exact (mul_le_mul_of_nonneg_left support hk').trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right num hn.le)
  refine ⟨m,am,mb,?_,?_⟩
  · intro y hy
    have yp := mp.trans hy.1
    apply (div_lt_iff₀ yp).mpr
    have bound : 32*k^3 ≤ U := by dsimp only [U]; nlinarith only [hk,sq_nonneg k]
    exact bound.trans_lt (by simpa only [mul_comm y r] using (div_lt_iff₀ rp).mp hy.1)
  · rw [max_eq_right (log_nonneg (h4.trans big.le)),hratio,log_div (div_pos rp ht).ne' (by positivity)]
    change _ ≤ log (4*U)+(log (r/t)-log (4*U)); linarith

theorem stable_common_step_window :
    ∃ γ : ℝ,0<γ ∧ ∀ k : ℕ,∃ D : ℝ,0 ≤ D ∧ ∀ (P : ProgressionSum) (q : ℕ) [NeZero q]
      (t : ℝ), P.length ≤ k → (∀ u ∈ P,u.progression.step=q) → 1 ≤ t →
      sharpConstant*max 0 (log ((activeSupport P).card/t))+
        γ*max 0 (log ((signedDistance P:ℝ)/t))-D ≤
        ∫ x in frequencyWindow q t,‖progressionSpectrum P x‖ ∂torusHaar := by
  classical
  obtain ⟨δ,hδ,scale⟩ := stable_grid_scale
  let γ := δ/π
  have gi : 0<γ := div_pos hδ pi_pos
  have γeq : π*γ=δ := by dsimp only [γ]; field_simp
  have ceq : π*sharpConstant=4/π := by unfold sharpConstant; field_simp; ring
  refine ⟨γ,gi,?_⟩; intro k
  obtain ⟨K,hK,localB⟩ := scale k
  let J : ℝ := 4*(2*k+1)
  let V : ℝ := 4*(32*((k:ℝ)+1)^3)
  let D : ℝ := (2*k)^2+1
  have k₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have j₁ : 1 ≤ J := by dsimp only [J]; linarith only [k₀]
  have v₁ : 1 ≤ V := by dsimp only [V]; nlinarith only [k₀,sq_nonneg (k:ℝ),pow_nonneg k₀ 3]
  have jp := zero_lt_one.trans_le j₁
  have d₀ : 0 ≤ D := by dsimp only [D]; positivity
  have err : 0 ≤ K*(4*D)/π := by positivity
  let cost := sharpConstant*log J+γ*log V+K*(4*D)/π
  have cp : 0 ≤ cost := add_nonneg (add_nonneg (mul_nonneg sharpConstant_pos.le (log_nonneg j₁))
    (mul_nonneg gi.le (log_nonneg v₁))) err
  refine ⟨cost,cp,?_⟩; intro P q inst t hk hs ht
  let H := Finset.univ.image (endpointRow P q)
  let n : ℝ := (activeSupport P).card
  let r : ℝ := signedDistance P
  let F := gridMass P (q := q)
  have fn (s : ℝ) : 0 ≤ F s := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (sum_nonneg (fun _ _ => norm_nonneg _))
  have tp := zero_lt_one.trans_le ht
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have rn : 0 ≤ r := Nat.cast_nonneg _
  have rs : r ≤ (k:ℝ)^2*n := by
    dsimp only [r,n]; exact_mod_cast (signedDistance_support P).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2))
  change sharpConstant*max 0 (log (n/t))+γ*max 0 (log (r/t))-cost ≤ _
  by_cases small : n/t ≤ J
  · have h1 := clippedLog_le (div_nonneg nn tp.le) j₁ small
    have ub : (k:ℝ)^2*J ≤ V := by dsimp only [J,V]; nlinarith only [k₀,sq_nonneg (k:ℝ),pow_nonneg k₀ 3]
    have h2 := clippedLog_le (div_nonneg rn tp.le) v₁ ((div_le_div_of_nonneg_right rs tp.le).trans
      (by rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left small (sq_nonneg _)).trans ub))
    apply le_trans _ (integral_nonneg fun _ => norm_nonneg _)
    dsimp only [cost]; linarith only [mul_le_mul_of_nonneg_left h1 sharpConstant_pos.le,mul_le_mul_of_nonneg_left h2 gi.le,err]
  have large := lt_of_not_ge small
  have ntp := jp.trans large
  have np := (div_pos_iff_of_pos_right tp).mp ntp
  let a : ℝ := (2*k+1)/n
  let b : ℝ := 1/(4*t)
  have ap : 0<a := by dsimp only [a]; positivity
  have bp : 0<b := by dsimp only [b]; positivity
  have ratio : b/a=(n/t)/J := by dsimp only [a,b,J]; field_simp [np.ne',tp.ne',show 2*(k:ℝ)+1 ≠ 0 by positivity]; ring
  have ab : a ≤ b := (one_le_div ap).mp (by rw [ratio]; exact (one_le_div jp).mpr large.le)
  obtain ⟨m,am,mb,cut,lm⟩ := bonus_window k₀ np rn tp ab rfl rfl rs
  change max 0 (log (r/t)) ≤ log V+log (b/m) at lm
  have radius : 2*b=1/(2*t) := by dsimp [b]; ring
  have half : 2*b ≤ 1/2 := by rw [radius]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have arc := gridMass_window P q (by linarith only [bp] : 0 ≤ 2*b) half radius.le
  let density (y : ℝ) := (2*π/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*(clusterError (clusterScales H) y/y)
  have lev (y : ℝ) (hy : y ∈ Ioc a b) :
      (4/π)/y ≤ density y ∧ (32*(k:ℝ)^3/y < r → (4/π+δ)/y ≤ density y) := by
    have yp := ap.trans hy.1
    have size : (2*k:ℝ)/y < n := by
      apply (div_lt_iff₀ yp).mpr
      have lo := (div_lt_iff₀ np).mp hy.1
      change 2*(k:ℝ) < n*y; linarith only [lo,mul_comm y n]
    have top := localB P q y hk hs yp (by linarith only [hy.2,half]) size
    have id : density y*y=(2*π*y/log 2)*(∫ s in (1:ℝ)..2,F (s*y))+K*clusterError (clusterScales H) y := by
      dsimp only [density]; rw [add_mul,show K*(clusterError (clusterScales H) y/y)*y=K*clusterError (clusterScales H) y by field_simp]; ring
    exact ⟨(div_le_iff₀ yp).mpr (id ▸ top.1),fun h => (div_le_iff₀ yp).mpr (id ▸ top.2 h)⟩
  have lower := integrate_two_scale_levels F (gridMass_continuous P) fn H ap am mb hK
    (fun y hy => (lev y hy).1) (fun y hy => (lev y ⟨am.trans_lt hy.1,hy.2⟩).2 (cut y hy))
  have cap : (H.card:ℝ) ≤ 2*(k:ℝ) := by
    have h : H.card ≤ Fintype.card (EndIndex P) := card_image_le.trans_eq card_univ
    have h' : Fintype.card (EndIndex P)=P.length*2 := by simp [EndIndex,Fintype.card_prod]
    rw [h'] at h; exact_mod_cast (h.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hk))
  have count : ((clusterScales H).card:ℝ) ≤ D := by
    have h : ((clusterScales H).card:ℝ) ≤ (H.card:ℝ)^2+1 := by exact_mod_cast clusterScales_card H
    exact h.trans (add_le_add_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) _)
  rw [ratio,log_div ntp.ne' jp.ne'] at lower
  rw [max_eq_right (log_nonneg (j₁.trans large.le))]
  have hl := mul_le_mul_of_nonneg_left arc pi_pos.le
  change π*(2*∫ x in (0:ℝ)..2*b,F x) ≤ _ at hl
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 4)) hK
  rw [show 2*π*(∫ x in (0:ℝ)..2*b,F x)=π*(2*(∫ x in (0:ℝ)..2*b,F x)) by ring] at lower
  have tot := lower.trans (add_le_add hl he)
  apply le_of_mul_le_mul_left (a := π) _ pi_pos
  dsimp only [cost]; simp only [mul_sub,mul_add,← mul_assoc,γeq,ceq]
  have cancel : π*(K*4*D/π)=K*(4*D) := by field_simp; ring
  linarith only [tot,mul_le_mul_of_nonneg_left lm hδ.le,cancel]

/-- Lemma 2.25 for a linked family with step ratios bounded by R. -/
theorem stable_linked_window_proved :
    ∃ γ : ℝ,0<γ ∧ ∀ k : ℕ,∀ R : ℝ,∃ C : ℝ,0 ≤ C ∧ ∀ (P : ProgressionSum) (q : ℕ) (t : ℝ),
      P.length ≤ k → 0<q → 1 ≤ t → (∀ u ∈ P,u.progression.step ∣ q ∧ (q:ℝ) ≤ R*u.progression.step) →
      sharpConstant*max 0 (log ((activeSupport P).card/t))+γ*max 0 (log ((signedDistance P:ℝ)/t))-C ≤
        ∫ x in frequencyWindow q t,‖progressionSpectrum P x‖ ∂torusHaar := by
  obtain ⟨γ,hγ,localB⟩ := stable_common_step_window
  refine ⟨γ,hγ,?_⟩; intro k R
  let J := ⌈R⌉₊
  obtain ⟨C,hC,low⟩ := localB (k*J)
  refine ⟨C,hC,?_⟩; intro P q t hk hq ht terms
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨Q,hQ,hs,heq⟩ := refine_common_step P q J hq (fun u hu => by
    obtain ⟨dv,bnd⟩ := terms u hu
    have num : ((q/u.progression.step:ℕ):ℝ)*u.progression.step=q := by exact_mod_cast Nat.div_mul_cancel dv
    have h := le_of_mul_le_mul_right (num.le.trans bnd) (by exact_mod_cast u.progression.step_pos : (0:ℝ) < u.progression.step)
    exact ⟨dv,by exact_mod_cast h.trans (Nat.le_ceil R)⟩)
  have supp : activeSupport Q=activeSupport P := by ext n; simp only [mem_activeSupport,heq]
  simpa only [supp,signedDistance_of_values Q P heq,spectrum_eq_of_values heq] using low Q q t (hQ.trans (Nat.mul_le_mul_right _ hk)) hs ht

end Littlewood
