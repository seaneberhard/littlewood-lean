module

public import Littlewood.CorrectionTerms
public import Littlewood.BlockReconstruction
public import Littlewood.BlockModulus
public import Littlewood.StepFamilies

@[expose] public section

/-! The induction step in Lemma 2.20. All output constants depend only on
the previous complexities, the initial window width and the energy bound. -/
noncomputable section
open Finset
namespace Littlewood

theorem deterministic_direction_step {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (s m : ℕ) :
    ∃ (C : ℕ) (t₀ : ℝ), ∀ t : ℝ, t₀ ≤ t → 0 < t → ∀ (q : ℕ), 0 < q →
    ∀ (I : Finset ℕ), I.card ≤ s → (∀ d ∈ I, q ≤ d) → ∀ (a : Coefficients) (P : ℕ → ProgressionSum),
    (∀ h ≤ ⌊c*t⌋₊, (P h).length ≤ m ∧ (∀ u ∈ P h, u.progression.step ∈ I) ∧
      coeffApprox (coeffDiff ((h:ℤ)*q) a) (P h) (Λ*t)) →
    ∃ T : ProgressionSum, T.length ≤ C ∧ (∀ v ∈ T, v.progression.step ∈ lcmFamily (insert q I)) ∧ coeffApprox a T (C*t) := by
  classical
  let B := 64*(s+1)
  let m₀ := 2*B*m
  let Lambda : ℝ := 8*(m₀+1:ℝ)
  have hLambda : 1 ≤ Lambda := by dsimp [Lambda]; linarith only [(Nat.cast_nonneg m₀ : (0:ℝ) ≤ m₀)]
  let R := ⌈Lambda^m₀⌉₊
  let J₀ := 2*m₀*R
  let Z := 1024*Λ
  obtain ⟨N,K,u,scale⟩ := choose_block_scale (R := R) (M := (m:ℝ)) (Z := Z) hc (Nat.cast_nonneg _) (Nat.cast_nonneg _) hΛ.le m₀ J₀
  let L := (1:ℝ)/64+K+2*m₀+1/16+1/2
  let C₀ := ⌈K+2*m₀+1⌉₊*N + 3^m₀*⌈(m₀:ℝ)+1/2⌉₊
  let C₁ := ⌈2*Λ+2*L^2*(3*Z+J₀)⌉₊
  let C := max C₀ C₁
  refine ⟨C,max u (2/c),?_⟩
  intro t ht₀ ht q hq I hI hmin a P app
  let H := ⌊c*t⌋₊
  have hct := (div_le_iff₀ hc).mp ((le_max_right ..).trans ht₀)
  have hH : 0 < H := Nat.floor_pos.mpr (by linarith)
  have hh (i : ℕ) (h : i ∈ range H) := app i (mem_range.mp h).le
  obtain ⟨T,r,X,hT,steps,hE,hX,hsmall,hfit⟩ := average_corrections a q H B hH (by dsimp [B]; omega) I
    (fun d hd => hq.trans_le (hmin d hd)) P m (fun i h => (hh i h).1)
    (fun i h => (hh i h).2.1) (fun i h => (hh i h).2.2)
  have hXZ : (X.card:ℝ) ≤ Z*t := by simpa [Z,mul_assoc] using hX
  let A := (univ : Finset (Fin T.length))
  let d (i : Fin T.length) := (T.get i).progression
  let w (i : Fin T.length) := weightOf (T.get i) B
  have hA : A.card ≤ m₀ := by simpa [A] using hT
  have hweight (F : Finset (Fin T.length)) : (∑ i ∈ F, |w i|) ≤ m₀ :=
    (sum_abs_weights F _ (show 0 < B by dsimp [B]; omega)).trans (by exact_mod_cast ((show F.card ≤ T.length by simpa using card_le_univ F).trans hT))
  obtain ⟨E,Q,J,hEA,hQeq,hd,hQpos,hQ',hJ,hsp,hchange⟩ := block_modulus A d hq
    (fun i _ => hmin _ (steps _ (List.get_mem ..))) hLambda
  have hpow := (pow_le_pow_right₀ hLambda hA).trans (Nat.le_ceil _)
  have hQ : (Q:ℝ) ≤ R*q := hQ'.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hJ₀ : J.card ≤ J₀ := hJ.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) (Nat.ceil_mono (pow_le_pow_right₀ hLambda hA)))
  obtain ⟨h,hpos,hterms,hscale,hcount,nearBudget,chain⟩ := scale t ((le_max_left ..).trans ht₀) ht
  let S := A \ E
  have hS : S.card ≤ m₀ := (card_le_card sdiff_subset).trans hA
  let f := latticeAverage a q H
  let v := component E d w
  have budget {U D : ℝ} (hb : ∀ n : ℕ, (n:ℝ) ≤ U*R → ((n:ℝ)*m+Real.sqrt (n*(Λ*t)))/H ≤ D) (x j : ℤ) (hj : |(j:ℝ)| ≤ U) :
      |f (x+j*Q)-f x| ≤ D := by
    apply lattice_modulus_oscillation hq hH hd hQ a (P H) (app H le_rfl).2.2 _ x j hj
    intro n hn; apply le_trans _ (hb n hn)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); gcongr
    exact_mod_cast (app H le_rfl).1
  have hv (x : ℤ) : |v x| ≤ m₀ :=
    (abs_sum_le_sum_abs w (signature E d x)).trans (hweight _)
  have hc' (x : ℤ) (hx : x ∉ J) : v x = v (x-Q) := by
    simp only [v,component_sum]; apply sum_congr rfl; intro i hi; rw [hchange x hx i hi]
  have hfrac : (I.card:ℝ)/B ≤ 1/64 := by
    apply (div_le_iff₀ (by dsimp [B]; positivity)).mpr
    dsimp [B]; push_cast; linarith only [show (I.card:ℝ) ≤ s by exact_mod_cast hI]
  have fit (x : ℤ) : |(a x:ℝ)-(f x+v x)-component S d w x| ≤ |r x|+1/64 := by
    have e := component_split hEA d w x
    rw [show component A d w x = (value T x:ℝ)/B from component_of_list ..] at e
    have he : (a x:ℝ)-(f x+v x)-component S d w x = a x-f x-(value T x:ℝ)/B := by
      dsimp only [v,S]; linarith only [e]
    rw [he]; exact (hfit x).trans (add_le_add_right hfrac _)
  have small (x : ℤ) (hx : x ∉ X) : |(a x:ℝ)-(f x+v x)-component S d w x| ≤ 1/16 := by
    linarith only [fit x,hsmall x hx]
  have nsize : h*J.card+2*X.card ≤ h*N := (Nat.add_le_add_right (Nat.mul_le_mul_left h hJ₀) _).trans (hcount _ hXZ)
  have sparse (i : Fin T.length) (hi : i ∈ S) : (8*(S.card+1):ℝ)*Q < (Q.lcm (d i).step:ℕ) := by
    apply lt_of_le_of_lt _ (hsp i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); dsimp [Lambda]; gcongr
  obtain ⟨P₀,P₁,hlen₀,step₀,hlen₁,step₁,energy⟩ := block_reconstruction S d w hQpos hpos a f v r X J N nsize
    ((Nat.mul_le_mul_left 8 hS).trans hterms) sparse hv hc'
    (fun x j hj => budget nearBudget x j (by exact_mod_cast hj))
    (fun x j hj => budget chain x j (by exact_mod_cast hj)) hE small fit
  have hQmem : Q ∈ lcmFamily (insert q I) := by
    let U := E.image (fun i => (d i).step)
    refine mem_lcmFamily.mpr ⟨insert q U,insert_subset_insert _ ?_,⟨q,mem_insert_self ..⟩,?_⟩
    · intro u hu; obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact steps _ (List.get_mem ..)
    · rw [lcm_insert,lcm_image]; exact hQeq.symm
  refine ⟨P₀++P₁,?_,?_,?_⟩
  · rw [List.length_append]; apply le_trans _ (le_max_left .. : C₀ ≤ C)
    apply Nat.add_le_add hlen₀
    exact hlen₁.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS) (Nat.ceil_mono (by linarith only [hweight S])))
  · intro p hp; rcases List.mem_append.mp hp with hp|hp
    · rw [step₀ p hp]; exact hQmem
    · obtain ⟨_,U,_,hn,he,_⟩ := step₁ p hp
      rw [he]; apply lcmFamily_closed U _ _ _ hn
      intro i _; exact mem_own_lcmFamily (mem_insert_of_mem (steps _ (List.get_mem ..)))
  · have hsc : (3:ℝ)*X.card+h*J.card ≤ (3*Z+J₀)*t := by
      have hb := mul_le_mul hscale (show (J.card:ℝ) ≤ J₀ by exact_mod_cast hJ₀) (Nat.cast_nonneg _) ht.le
      linarith only [hb,hXZ]
    have hC : 2*Λ+2*L^2*(3*Z+J₀) ≤ C := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right C₀ C₁)
    intro F; apply (energy F).trans
    change 2*(Λ*t)+2*L^2*(3*X.card+h*J.card) ≤ C*t
    linarith only [mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2*L^2 by positivity),mul_le_mul_of_nonneg_right hC ht.le]

end Littlewood
