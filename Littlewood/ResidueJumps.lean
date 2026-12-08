module

public import Littlewood.ClusterDichotomy
public import Littlewood.IntervalJumps
public import Littlewood.IntervalReduction

@[expose] public section

/-! Common-step progressions as signed jumps, labelled by their residue.
Moving one jump by d rows can affect only d integers. -/
noncomputable section
open Finset Real
namespace Littlewood

def residuePrefix {ι : Type*} [Fintype ι] {q : ℕ} (w row : ι → ℤ) (b : ι → ZMod q) (x : ℤ) : ℤ :=
  ∑ i, if b i=(x:ZMod q) ∧ row i ≤ x/(q:ℤ) then w i else 0

def endpointRow (P : ProgressionSum) (q : ℕ) (i : EndIndex P) : ℤ :=
  let p := (P.get i.1).progression
  if i.2 then p.first/q+p.length else p.first/q

def endpointResidue (P : ProgressionSum) (q : ℕ) (i : EndIndex P) : ZMod q := (P.get i.1).progression.first

private theorem signed_interval_indicator (u v t c : ℤ) (huv : u ≤ v)
    (p : Prop) [Decidable p] :
    (if p ∧ v ≤ t then -c else 0) + (if p ∧ u ≤ t then c else 0) =
      (if p then c * (if u ≤ t ∧ t < v then 1 else 0) else 0) := by
  split_ifs <;> simp_all <;> omega

theorem residuePrefix_eq_value (P : ProgressionSum) {q : ℕ} [NeZero q] (hs : ∀ u ∈ P,u.progression.step=q)
    (x : ℤ) : residuePrefix (intervalJump P) (endpointRow P q) (endpointResidue P q) x=value P x := by
  rw [residuePrefix,Fintype.sum_prod_type,value,← Fin.sum_univ_fun_getElem P (fun u => u.value x)]
  apply sum_congr rfl; intro i _
  have h := term_fibre_value (P.get i) (hs _ (List.get_mem ..)) (x:ZMod q) (x/q)
  rw [liftResidue_div] at h
  change _=(P.get i).value x
  rw [h]
  have eq := mem_unit_interval (unitTerm (P.get i) q).progression rfl (x/q)
  change _ ↔ (P.get i).progression.first/q ≤ x/q ∧ x/q < (P.get i).progression.first/q+(P.get i).progression.length at eq
  have n : (0:ℤ) ≤ (P.get i).progression.length := by positivity
  simp only [Fintype.sum_bool,endpointRow,endpointResidue,intervalJump,Bool.false_eq_true,if_true,if_false,Term.value,indicator,eq]
  simp only [unitTerm]
  apply signed_interval_indicator
  omega

def residueMass {ι : Type*} [Fintype ι] {q : ℕ} (w r : ι → ℤ) (b : ι → ZMod q)
    (j : ℤ) (a : ZMod q) := ∑ i,if r i=j ∧ b i=a then w i else 0

theorem residuePrefix_grouped {ι : Type*} [Fintype ι] {q : ℕ} (w r : ι → ℤ) (b : ι → ZMod q) (x : ℤ) :
    residuePrefix w r b x=groupedPrimitive (univ.image r) (residueMass w r b) x := by
  classical
  have split (j : ℤ) : (if j ≤ x/(q:ℤ) then residueMass w r b j (x:ZMod q) else 0) =
      ∑ i,if r i=j ∧ b i=(x:ZMod q) ∧ j ≤ x/(q:ℤ) then w i else 0 := by
    by_cases h : j ≤ x/(q:ℤ) <;> simp [residueMass,h]
  simp only [groupedPrimitive,split]; rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_eq_single (r i)]
  · split_ifs <;> simp_all
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (mem_image_of_mem _ (mem_univ i)))

/-- On any finite set, the exceptional count caused by moving endpoints
is bounded by their total movement in row coordinates. -/
theorem residuePrefix_move_count {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (w f r : ι → ℤ) (b : ι → ZMod q) (S : Finset ℤ) :
    ((S.filter (fun x => residuePrefix w f b x ≠ residuePrefix w r b x)).card:ℤ) ≤
      ∑ i, |f i-r i| := by
  classical
  let J (i : ι) := Ico (min (f i) (r i)) (max (f i) (r i))
  let Z (i : ι) := (J i).image (liftResidue (b i))
  have cover : S.filter (fun x => residuePrefix w f b x ≠ residuePrefix w r b x) ⊆ univ.biUnion Z := by
    intro x hx; by_contra hn; apply (mem_filter.mp hx).2
    apply sum_congr rfl; intro i _
    by_cases eq : b i=(x:ZMod q)
    · have outside : x/(q:ℤ) ∉ J i := by
        intro hj; exact hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,hj,by rw [eq,liftResidue_div]⟩⟩)
      simp only [J,mem_Ico,min_le_iff,lt_max_iff] at outside
      have iff' : f i ≤ x/(q:ℤ) ↔ r i ≤ x/(q:ℤ) := by omega
      simp only [eq,iff']
    · simp [eq]
  have card (i : ι) : ((Z i).card:ℤ) ≤ |f i-r i| := by
    have h := Int.card_Ico_of_le (min (f i) (r i)) (max (f i) (r i)) min_le_max
    have hc : ((Z i).card:ℤ) ≤ (J i).card := by exact_mod_cast (card_image_le : (Z i).card ≤ (J i).card)
    apply hc.trans
    change ((Ico _ _).card:ℤ) ≤ _
    rw [h]
    rcases le_total (f i) (r i) with he|he
    · rw [max_eq_right he,min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)]; omega
    · rw [max_eq_left he,min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
  have hl := (card_le_card cover).trans card_biUnion_le
  exact (by exact_mod_cast hl : (_:ℤ) ≤ (∑ i,(Z i).card:ℕ)).trans (by rw [Nat.cast_sum]; exact sum_le_sum (fun i _ => card i))

/-- The squared error of the two integer primitives on any finite set. -/
theorem residuePrefix_move_energy {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (w f r : ι → ℤ) (b : ι → ZMod q) (S : Finset ℤ) :
    (∑ x ∈ S,(residuePrefix w f b x-residuePrefix w r b x)^2) ≤
      (2*∑ i, |w i|)^2*(∑ i, |f i-r i|) := by
  classical
  let W := ∑ i,|w i|
  have bound (rows : ι → ℤ) (x : ℤ) : |residuePrefix w rows b x| ≤ W := by
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i _; split_ifs; exact le_rfl; simp
  have lim (x : ℤ) : (residuePrefix w f b x-residuePrefix w r b x)^2 ≤ (2*W)^2 := by
    have h := (abs_sub _ _).trans (add_le_add (bound f x) (bound r x))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h]) 2
  let D := S.filter (fun x => residuePrefix w f b x ≠ residuePrefix w r b x)
  rw [← sum_subset (s₁ := D) (s₂ := S) (filter_subset ..) (fun x hx h => by
    have e : residuePrefix w f b x=residuePrefix w r b x := by_contra (fun hn => h (mem_filter.mpr ⟨hx,hn⟩))
    rw [e,sub_self,zero_pow (by decide)])]
  apply (sum_le_sum (fun x (_ : x ∈ D) => lim x)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (D.card:ℤ)]
  exact mul_le_mul_of_nonneg_left (residuePrefix_move_count w f r b S) (sq_nonneg _)

end Littlewood
