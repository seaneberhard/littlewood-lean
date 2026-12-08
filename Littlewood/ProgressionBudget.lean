module

public import Littlewood.ClassCancellation

@[expose] public section

/-! Preserve the whole sharp coefficient for one distinguished class.
The losses for pairs involving it are charged to their other class. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

theorem distinguished_class_surplus {ι : Type*} [DecidableEq ι] (I : Finset ι) {w : ι} (hw : w ∈ I)
    (L M gain : ι → ℝ) (E : ι → ι → ℝ) {c C K δ Z β : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hL : ∀ i ∈ I, 0 ≤ L i) (hm : ∀ i ∈ I, c*L i+gain i-C ≤ M i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → E i j ≤ K+δ*min (L i) (L j))
    (htot : (∑ i ∈ I, M i)-(∑ i ∈ I, ∑ j ∈ I.erase i, E i j) ≤ Z)
    (habsorb : ((I.card:ℝ)+1)*δ+β ≤ c) :
    c*L w+(∑ i ∈ I,gain i)+β*(∑ i ∈ I.erase w,L i)-I.card*C-(I.card:ℝ)^2*K ≤ Z := by
  classical
  let N := (I.card:ℝ)
  let R := I.erase w
  let T := ∑ i ∈ R, L i
  let row (i : ι) := ∑ j ∈ I.erase i, E i j
  have hT : 0 ≤ T := sum_nonneg fun i hi => hL i (mem_of_mem_erase hi)
  have hrow (i) (hi : i ∈ I) : row i ≤ N*K+N*δ*L i := by
    have h := sum_le_sum (s := I.erase i) (fun j hj => (hpair i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left ..) hδ) K))
    have hc : ((I.erase i).card:ℝ) ≤ N := by dsimp [N]; exact_mod_cast card_le_card (erase_subset i I)
    apply h.trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (add_nonneg hK (mul_nonneg hδ (hL i hi)))).trans_eq
    ring
  have special : row w ≤ N*K+δ*T := by
    have h := sum_le_sum (s := R) (fun j hj => (hpair w hw j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right ..) hδ) K))
    apply h.trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by dsimp [R,N]; exact_mod_cast card_le_card (erase_subset w I)) hK) _
  have loss : (∑ i ∈ I, row i) ≤ N^2*K+((N+1)*δ)*T := by
    rw [← sum_erase_add _ _ hw]
    apply (add_le_add (sum_le_sum (fun i hi => hrow i (mem_of_mem_erase hi))) special).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have card : (R.card:ℝ)+1=N := by dsimp [R,N]; exact_mod_cast card_erase_add_one hw
    change (R.card:ℝ)*(N*K)+(N*δ)*T+(N*K+δ*T) ≤ _
    apply le_of_eq
    rw [show N^2*K = ((R.card:ℝ)+1)*(N*K) by rw [card]; ring]
    ring
  have mass := sum_le_sum hm
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← sum_erase_add I L hw] at mass
  change c*(T+L w)+(∑ i ∈ I,gain i)-N*C ≤ _ at mass
  change _-(∑ i ∈ I,row i) ≤ Z at htot
  change c*L w+(∑ i ∈ I,gain i)+β*T-N*C-N^2*K ≤ Z
  linarith only [mass,loss,htot,mul_le_mul_of_nonneg_right habsorb hT]

theorem distinguished_class_lower {ι : Type*} [DecidableEq ι] (I : Finset ι) {w : ι} (hw : w ∈ I)
    (L M : ι → ℝ) (E : ι → ι → ℝ) {c C K δ Z : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hL : ∀ i ∈ I, 0 ≤ L i) (hm : ∀ i ∈ I, c*L i-C ≤ M i)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → E i j ≤ K+δ*min (L i) (L j))
    (htot : (∑ i ∈ I, M i)-(∑ i ∈ I, ∑ j ∈ I.erase i, E i j) ≤ Z)
    (habsorb : ((I.card:ℝ)+1)*δ ≤ c) :
    c*L w-I.card*C-(I.card:ℝ)^2*K ≤ Z := by
  simpa only [sum_const_zero,add_zero,zero_mul] using
    distinguished_class_surplus I hw L M (fun _ => 0) E hK hδ hL
      (fun i hi => by simpa only [add_zero] using hm i hi) hpair htot (β := 0) (by simpa only [add_zero] using habsorb)

theorem card_log_class_bound {N k n t : ℝ} (ht : 0 < t) (hN : 0 < N) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hc : N ≤ t+k*n) : log (N/t) ≤ log (k+1)+max 0 (log (n/t)) := by
  let u := max 1 (n/t)
  have hu : 0 < u := zero_lt_one.trans_le (le_max_left ..)
  have hmax : log u = max 0 (log (n/t)) := by
    rcases le_total (n/t) 1 with h|h
    · rw [show u=1 from max_eq_left h,log_one,max_eq_left]
      exact Real.log_nonpos (div_nonneg hn ht.le) h
    · rw [show u=n/t from max_eq_right h,max_eq_right (log_nonneg h)]
  rw [← hmax,← log_mul (by positivity : k+1 ≠ 0) hu.ne']
  apply Real.log_le_log (div_pos hN ht)
  calc
    _ ≤ (t+k*n)/t := div_le_div_of_nonneg_right hc ht.le
    _ = 1+k*(n/t) := by field_simp
    _ ≤ u+k*u := add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_right ..) hk)
    _ = _ := by ring

end Littlewood
