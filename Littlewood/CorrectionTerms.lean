module

public import Littlewood.AverageCorrections
public import Littlewood.WindowScale

@[expose] public section

/-! Weighted correction terms and oscillation under a multiple of the
original lattice step. -/
noncomputable section
open Finset
namespace Littlewood

def weightOf (t : Term) (B : ℕ) : ℝ := (if t.positive then 1 else -1)/(B:ℝ)

def component {ι : Type*} [DecidableEq ι] (E : Finset ι) (d : ι → AP) (w : ι → ℝ) (x : ℤ) :=
  ∑ i ∈ signature E d x, w i

theorem component_sum {ι : Type*} [DecidableEq ι] (E : Finset ι) (d : ι → AP) (w : ι → ℝ) (x : ℤ) :
    component E d w x = ∑ i ∈ E, w i*(indicator (d i).points x:ℝ) := by
  unfold component signature; rw [sum_filter]; apply sum_congr rfl; intro i _
  by_cases h : x ∈ (d i).points <;> simp [indicator,h]

theorem component_split {ι : Type*} [DecidableEq ι] {E I : Finset ι} (h : E ⊆ I) (d : ι → AP) (w : ι → ℝ) (x : ℤ) :
    component E d w x+component (I \ E) d w x = component I d w x := by
  simp only [component_sum]; rw [add_comm]; exact sum_sdiff h

theorem component_of_list (T : ProgressionSum) (B : ℕ) (x : ℤ) :
    component univ (fun i : Fin T.length => (T.get i).progression) (fun i => weightOf (T.get i) B) x = (value T x:ℝ)/B := by
  rw [component_sum]
  have term (i : Fin T.length) : weightOf (T.get i) B*(indicator (T.get i).progression.points x:ℝ) = ((T.get i).value x:ℝ)/B := by
    cases hb : (T.get i).positive <;> simp [weightOf,Term.value,hb,div_mul_eq_mul_div]
  simp_rw [term,← sum_div]
  congr 1
  have eq : T.map (fun u => (u.value x:ℝ)) = List.ofFn (fun i : Fin T.length => ((T.get i).value x:ℝ)) := by
    apply List.ext_getElem; · simp
    intro i hi hi'; simp
  rw [value,Int.cast_list_sum,List.map_map]; change _ = (T.map (fun u => (u.value x:ℝ))).sum; rw [eq,List.sum_ofFn]

theorem sum_abs_weights {ι : Type*} (E : Finset ι) (a : ι → Term) {B : ℕ} (hB : 0 < B) :
    (∑ i ∈ E, |weightOf (a i) B|) ≤ E.card := by
  have h (i : ι) : |weightOf (a i) B| ≤ 1 := by
    have one : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    unfold weightOf; rw [abs_div,abs_of_nonneg (Nat.cast_nonneg B : (0:ℝ) ≤ B)]
    apply (div_le_iff₀ (by exact_mod_cast hB : (0:ℝ) < B)).mpr
    cases (a i).positive <;> simpa using one
  simpa using sum_le_sum (s := E) (fun i _ => h i)

theorem lattice_modulus_oscillation {q Q H : ℕ} (hq : 0 < q) (hH : 0 < H) (hd : q ∣ Q) {R K U D : ℝ}
    (hQ : (Q:ℝ) ≤ R*q) (a : Coefficients) (P : ProgressionSum) (hP : coeffApprox (coeffDiff ((H:ℤ)*q) a) P D)
    (hbudget : ∀ n : ℕ, (n:ℝ) ≤ U*R → ((n:ℝ)*P.length+Real.sqrt (n*D))/H ≤ K)
    (x j : ℤ) (hj : |(j:ℝ)| ≤ U) : |latticeAverage a q H (x+j*Q)-latticeAverage a q H x| ≤ K := by
  let k := Q/q
  have he : k*q = Q := Nat.div_mul_cancel hd
  have hk : (k:ℝ) ≤ R := (le_of_mul_le_mul_right (by rw [← he,Nat.cast_mul] at hQ; exact hQ) (by exact_mod_cast hq : (0:ℝ) < q))
  let n := j.natAbs*k
  have hn : (n:ℝ) ≤ U*R := by
    have ha : (j.natAbs:ℝ) = |(j:ℝ)| := by simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun a : ℤ => (a:ℝ)) (Int.natCast_natAbs j)
    dsimp [n]; rw [Nat.cast_mul,ha]; exact mul_le_mul hj hk (Nat.cast_nonneg _) (le_trans (abs_nonneg _) hj)
  have en : (n:ℤ)*q = |j| * Q := by dsimp [n]; push_cast; rw [mul_assoc,← Nat.cast_mul,he]
  by_cases h : 0 ≤ j
  · have hz : x+j*Q-(n:ℤ)*q = x := by rw [en,abs_of_nonneg h]; abel
    have h := window_oscillation a hq hH P hP (x+j*Q) n
    rw [hz] at h; exact h.trans (hbudget n hn)
  · have hz : x-(n:ℤ)*q = x+j*Q := by rw [en,abs_of_neg (lt_of_not_ge h)]; ring
    have h := window_oscillation a hq hH P hP x n
    rw [hz,abs_sub_comm] at h; exact h.trans (hbudget n hn)

end Littlewood
