module

public import Littlewood.RuzsaCover

@[expose] public section

/-! Progression sums within a class and the uniform separation of distinct
classes, as in Lemma 3.10. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Littlewood
namespace ThickProgression

def join (P Q : ThickProgression) : ThickProgression :=
  ⟨P.radius+Q.radius,add_pos P.radius_pos Q.radius_pos,P.steps++Q.steps⟩

private theorem offsets_append (p q : List (Torus × ℕ)) : offsets (p++q) = offsets p+offsets q := by
  induction p with
  | nil => change offsets q = (0:Finset Torus)+offsets q; rw [zero_add]
  | cons e p ih => obtain ⟨θ,L⟩ := e; simp [offsets,ih,add_assoc]

private def arc (r : ℝ) : Set Torus := (fun a : ℝ => (a:Torus)) '' Icc (-r) r

private theorem arc_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : arc (r+s) = arc r + arc s := by
  ext x; constructor
  · rintro ⟨a,ha,rfl⟩
    let u := min r (a+s)
    have hu : u ∈ Icc (-r) r := ⟨le_min (by linarith) (by linarith [ha.1]),min_le_left ..⟩
    have hv : a-u ∈ Icc (-s) s := by
      dsimp [u]; rcases le_total r (a+s) with h | h
      · rw [min_eq_left h]; exact ⟨by linarith,by linarith [ha.2]⟩
      · rw [min_eq_right h]; exact ⟨by linarith,by linarith⟩
    exact ⟨(u:Torus),⟨u,hu,rfl⟩,((a-u:ℝ):Torus),⟨a-u,hv,rfl⟩,by change (u:Torus)+((a-u:ℝ):Torus)=(a:Torus); rw [← AddCircle.coe_add]; congr 1; ring⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,⟨by linarith [ha.1,hb.1],add_le_add ha.2 hb.2⟩,AddCircle.coe_add _ _ _⟩

theorem carrier_join (P Q : ThickProgression) : (P.join Q).carrier = P.carrier+Q.carrier := by
  change arc (P.radius+Q.radius) + (offsets (P.steps++Q.steps):Set Torus) = _
  rw [arc_add P.radius_pos.le Q.radius_pos.le,offsets_append,Finset.coe_add]
  exact add_add_add_comm _ _ _ _

theorem offsets_zero (s : List (Torus × ℕ)) : 0 ∈ offsets s := by
  induction s with
  | nil => simp [offsets]
  | cons e s ih =>
    obtain ⟨θ,L⟩ := e
    apply Finset.mem_add.mpr
    refine ⟨0,Finset.mem_image.mpr ⟨0,?_,zero_zsmul _⟩,0,ih,zero_add _⟩
    simp

theorem zero_carrier (P : ThickProgression) : 0 ∈ P.carrier :=
  ⟨0,⟨(0:ℝ),⟨by linarith [P.radius_pos],P.radius_pos.le⟩,AddCircle.coe_zero _⟩,0,offsets_zero _,zero_add _⟩

def classSum (P : ThickProgression) : List ThickProgression → ThickProgression
  | [] => P
  | q::qs => q.join (classSum P qs)

theorem classSum_contains (P : ThickProgression) (qs : List ThickProgression) :
    ∀ q ∈ P::qs, q.carrier ⊆ (classSum P qs).carrier := by
  induction qs with
  | nil => intro q h; simp only [List.mem_singleton] at h; subst q; exact Subset.rfl
  | cons q qs ih =>
    intro p hp; rw [classSum,carrier_join]
    by_cases h : p=q
    · subst p; exact fun x hx => ⟨x,hx,0,zero_carrier _,add_zero _⟩
    · have hp' : p ∈ P::qs := by simpa [List.mem_cons,h,or_assoc] using hp
      exact fun x hx => ⟨0,zero_carrier _,x,ih _ hp' hx,zero_add _⟩

theorem classSum_rank (P : ThickProgression) (qs : List ThickProgression) :
    (classSum P qs).steps.length = P.steps.length + (qs.map (fun q => q.steps.length)).sum := by
  induction qs with
  | nil => simp [classSum]
  | cons q qs ih => simp [classSum,join,ih]; omega

/-- A finite same-class sum is covered by boundedly many translates of a
single representative. The constant is uniform over all the step values. -/
theorem classSum_cover (P : ThickProgression) (qs : List ThickProgression) (D : ℕ)
    (hpos : 0 < torusHaar.real P.carrier)
    (hpair : ∀ q ∈ qs, torusHaar.real (q.carrier+P.carrier) ≤ D*torusHaar.real P.carrier) :
    ∃ F : Finset Torus, F.card ≤ (D*(2^(P.steps.length+1))^2)^qs.length ∧
      (classSum P qs).carrier ⊆ (F:Set Torus)+P.carrier := by
  let C := 2^(P.steps.length+1)
  obtain ⟨G,hG,hGG⟩ := P.double_cover
  induction qs with
  | nil =>
    exact ⟨{0},by simp,by simp [classSum]⟩
  | cons q qs ih =>
    obtain ⟨F,hF,hcov⟩ := ih (fun p hp => hpair p (List.mem_cons_of_mem _ hp))
    obtain ⟨E,_,hE,he⟩ := ruzsa_cover q.carrier P.carrier P.compact_carrier hpos
    have hED : E.card ≤ D := by exact_mod_cast (mul_le_mul_iff_left₀ hpos).mp (hE.trans (hpair q (by simp)))
    rw [sub_carriers] at he
    have hE' : q.carrier ⊆ ((E+G:Finset Torus):Set Torus)+P.carrier := by
      rw [Finset.coe_add,add_assoc]; exact he.trans (add_subset_add Subset.rfl hGG)
    refine ⟨((E+G)+F)+G,?_,?_⟩
    · have heG : (E+G).card ≤ D*C := Finset.card_add_le.trans (Nat.mul_le_mul hED hG)
      have h' := Finset.card_add_le (s := ((E+G)+F)) (t := G) |>.trans
        (Nat.mul_le_mul (Finset.card_add_le.trans (Nat.mul_le_mul heG hF)) hG)
      apply h'.trans_eq; simp only [List.length_cons,pow_succ]; dsimp only [C]; ring
    · rw [classSum,carrier_join]
      apply (add_subset_add hE' hcov).trans
      rw [add_add_add_comm,← Finset.coe_add,Finset.coe_add ((E+G)+F) G,add_assoc (((E+G)+F:Finset Torus):Set Torus)]
      exact add_subset_add Subset.rfl hGG

end ThickProgression

/-- Uniform o(1/t) overlap. Bounded rescaled volumes of the two differences
control the numerator, and the rescaled measure of the cross difference
diverges. This includes dilates and arbitrary torus translates. -/
theorem uniform_overlap_decay (t : ℕ → ℝ) (A B U V : ℕ → Set Torus) {C D : ℝ}
    (ht : ∀ n, 0 ≤ t n) (hcomp : ∀ n, IsCompact (A n) ∧ IsCompact (B n) ∧ IsCompact (U n) ∧ IsCompact (V n))
    (hA : ∀ᶠ n in atTop, t n*torusHaar.real (A n-U n) ≤ C)
    (hB : ∀ᶠ n in atTop, t n*torusHaar.real (V n-B n) ≤ D)
    (hcross : Tendsto (fun n => t n*torusHaar.real (A n-B n)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : Torus, t n*torusHaar.real (U n ∩ translateSet θ (V n)) < ε := by
  intro ε hε
  filter_upwards [hA,hB,hcross.eventually_gt_atTop (max 0 (C*D/ε))] with n h₁ h₂ hbig θ
  let x := t n*torusHaar.real (A n-B n)
  have hx : 0 < x := (le_max_left ..).trans_lt hbig
  have hεx : C*D < ε*x := by rw [mul_comm ε x]; exact (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hbig)
  apply (mul_lt_mul_iff_left₀ hx).mp
  have hr := ruzsa_intersection (A n) (B n) (U n) (V n) (hcomp n).1 (hcomp n).2.1 (hcomp n).2.2.1 (hcomp n).2.2.2 θ
  have hR := mul_le_mul h₁ h₂ (mul_nonneg (ht _) measureReal_nonneg) ((mul_nonneg (ht _) measureReal_nonneg).trans h₁)
  dsimp only [x] at *
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (t n)),hR,hεx]

end Littlewood
