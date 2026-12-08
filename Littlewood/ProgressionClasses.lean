module

public import Littlewood.ClassCancellation
public import Littlewood.LinkedSteps
public import Littlewood.WindowOscillation
public import Littlewood.AverageCorrections

@[expose] public section

/-! Actual signed sums on the classes of linked steps in Proposition
2.27. The support size refers to the sum after cancellation. -/
noncomputable section
open Finset MeasureTheory
namespace Littlewood

def termSpectrum (u : Term) (x : Torus) : ℂ := (if u.positive then 1 else -1)*positiveSum u.progression.points x

theorem norm_termSpectrum (u : Term) (x : Torus) : ‖termSpectrum u x‖ = ‖positiveSum u.progression.points x‖ := by
  dsimp [termSpectrum]; split <;> simp

def activeSupport (P : ProgressionSum) : Finset ℤ := (progressionCoeffs P).support

theorem mem_activeSupport (P : ProgressionSum) (x : ℤ) : x ∈ activeSupport P ↔ value P x ≠ 0 := by
  rw [activeSupport,Finsupp.mem_support_iff,progressionCoeffs_apply]

private theorem restricted_term_sum (S : Finset ℤ) (u : Term) (hs : u.progression.points ⊆ S) (x : Torus) :
    (∑ n ∈ S, ((u.value n:ℤ):ℂ)*fourier n x) = termSpectrum u x := by
  rw [← sum_subset hs (fun n (_ : n ∈ S) hn => by simp [Term.value,indicator,hn])]
  dsimp [termSpectrum,positiveSum]; rw [trigPoly_apply,mul_sum]
  apply sum_congr rfl; intro n hn
  cases u with
  | mk b p => cases b <;> simp_all [Term.value,indicator]

theorem progressionSpectrum_terms (P : ProgressionSum) (x : Torus) :
    progressionSpectrum P x = ∑ i : Fin P.length, termSpectrum (P.get i) x := by
  classical
  rw [progressionSpectrum,trigPoly_apply]
  have eq (n : ℤ) : value P n = ∑ i : Fin P.length, (P.get i).value n := (Fin.sum_univ_fun_getElem P (fun u => u.value n)).symm
  simp_rw [eq,Int.cast_sum,sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro i _
  apply restricted_term_sum; intro n hn
  simp only [domain,empty_union,mem_biUnion,List.mem_toFinset]
  exact ⟨_,List.getElem_mem ..,hn⟩

theorem spectrum_support_bound (P : ProgressionSum) (x : Torus) :
    ‖progressionSpectrum P x‖ ≤ P.length*(activeSupport P).card := by
  rw [progressionSpectrum,trigPoly_apply]
  have sub : activeSupport P ⊆ domain ∅ P := by
    intro j hj; by_contra h; exact (mem_activeSupport ..).mp hj (value_eq_zero_outside P j (by simpa [domain] using h))
  rw [← sum_subset sub (fun j (_ : j ∈ domain ∅ P) hj => by simp [not_ne_iff.mp fun he => hj ((mem_activeSupport ..).mpr he)])]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ activeSupport P, (P.length:ℝ) := sum_le_sum fun j _ => by
      rw [norm_mul,norm_character,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      exact_mod_cast abs_progression_value P j
    _ = _ := by simp [mul_comm]

def subProgressions {ι : Type*} (T : ι → Term) (S : Finset ι) : ProgressionSum := S.toList.map T

theorem subProgressions_length {ι : Type*} (T : ι → Term) (S : Finset ι) : (subProgressions T S).length = S.card := by simp [subProgressions]

theorem subProgressions_value {ι : Type*} (T : ι → Term) (S : Finset ι) (x : ℤ) :
    value (subProgressions T S) x = ∑ i ∈ S, (T i).value x := by simp [subProgressions,value,List.map_map,Function.comp_def,sum_map_toList]

theorem subProgressions_spectrum {ι : Type*} (T : ι → Term) (S : Finset ι) (x : Torus) :
    progressionSpectrum (subProgressions T S) x = ∑ i ∈ S, termSpectrum (T i) x := by
  rw [progressionSpectrum_terms]
  calc
    _ = ((subProgressions T S).map (fun u => termSpectrum u x)).sum := Fin.sum_univ_fun_getElem _ _
    _ = _ := by
      simp [subProgressions,List.map_map,Function.comp_def,sum_map_toList]

theorem subProgressions_norm {ι : Type*} (T : ι → Term) (S : Finset ι) (x : Torus) :
    ‖progressionSpectrum (subProgressions T S) x‖ ≤ ∑ i ∈ S, ‖positiveSum (T i).progression.points x‖ := by
  rw [subProgressions_spectrum]; simpa only [norm_termSpectrum] using norm_sum_le S (fun i => termSpectrum (T i) x)

def linkedClasses {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (Λ : ℝ) := univ.image (stepClass d Λ)

theorem stepClass_eq_iff {ι : Type*} [Fintype ι] (d : ι → ℕ) (Λ : ℝ) (i j : ι) :
    stepClass d Λ j = stepClass d Λ i ↔ j ∈ stepClass d Λ i := by
  constructor
  · intro e; rw [← e]; exact (mem_stepClass ..).mpr (.refl _)
  · intro h; have rel := (mem_stepClass ..).mp h
    ext x; simp only [mem_stepClass]
    exact ⟨fun hx => .trans _ _ _ rel hx,fun hx => .trans _ _ _ (.symm _ _ rel) hx⟩

theorem linkedClasses_sum {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G] (d : ι → ℕ) (Λ : ℝ) (f : ι → G) :
    ∑ S ∈ linkedClasses d Λ, ∑ i ∈ S, f i = ∑ i, f i := by
  classical
  have eq (S) (hS : S ∈ linkedClasses d Λ) : univ.filter (fun i => stepClass d Λ i = S) = S := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    ext i; simp [stepClass_eq_iff]
  have h := sum_fiberwise_of_maps_to (s := univ) (t := linkedClasses d Λ) (g := stepClass d Λ)
    (fun i _ => mem_image_of_mem _ (mem_univ i)) f
  exact (sum_congr rfl fun S hS => congrArg (fun X : Finset ι => ∑ i ∈ X, f i) (eq S hS).symm).trans h

theorem support_card_cover (A : Finset ℤ) (P : ProgressionSum) (Λ : ℝ) :
    let T (i : Fin P.length) := (P.get i)
    let d (i : Fin P.length) := (T i).progression.step
    (A.card:ℤ) ≤ errorEnergy A P + ∑ S ∈ linkedClasses d Λ, ((activeSupport (subProgressions T S)).card:ℤ) := by
  classical
  intro T d
  let C := linkedClasses d Λ
  let S (J : Finset (Fin P.length)) := activeSupport (subProgressions T J)
  have sub : A ⊆ exceptions A P ∪ C.biUnion S := by
    intro x hx
    by_cases he : x ∈ exceptions A P
    · exact mem_union_left _ he
    · apply mem_union_right; by_contra hn
      have hzero (J) (hJ : J ∈ C) : value (subProgressions T J) x = 0 :=
        not_ne_iff.mp (fun h => hn (mem_biUnion.mpr ⟨J,hJ,(mem_activeSupport ..).mpr h⟩))
      have eq := linkedClasses_sum d Λ (fun i => (T i).value x)
      rw [sum_eq_zero (fun J hJ => (subProgressions_value T J x).symm.trans (hzero J hJ))] at eq
      have sum := Fin.sum_univ_fun_getElem P (fun u => u.value x)
      change 0 = ∑ i : Fin P.length, (P.get i).value x at eq
      have eq := eq.trans sum
      have ex := not_ne_iff.mp ((mem_exceptions_iff.not).mp he)
      change 0 = value P x at eq
      simp [indicator,hx,← eq] at ex
  have count := (card_le_card sub).trans (card_union_le _ _)
  exact (show (A.card:ℤ) ≤ (exceptions A P).card + ∑ J ∈ C, ((S J).card:ℤ) by
    exact_mod_cast count.trans (Nat.add_le_add_left (card_biUnion_le ..) _)).trans (add_le_add_left (exception_count_le_energy A P) _)

end Littlewood
