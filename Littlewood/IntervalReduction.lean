module

public import Littlewood.ResidueWindows

@[expose] public section

/-! A one-dimensional reduction of the leading term in Lemma 2.25.
All intervals in the remaining hypothesis now have step one. -/
noncomputable section
open Finset MeasureTheory Real
namespace Littlewood

def liftResidue {q : ℕ} (b : ZMod q) (y : ℤ) : ℤ := b.val+(q:ℤ)*y

private theorem liftResidue_injective {q : ℕ} [NeZero q] (b : ZMod q) : Function.Injective (liftResidue b) :=
  fun _ _ he => mul_left_cancel₀ (by exact_mod_cast (NeZero.ne q) : (q:ℤ) ≠ 0) (add_left_cancel he)

private theorem cast_liftResidue {q : ℕ} (b : ZMod q) [NeZero q] (y : ℤ) : ((liftResidue b y:ℤ):ZMod q)=b := by
  simp [liftResidue]

theorem liftResidue_div (q : ℕ) [NeZero q] (x : ℤ) :
    liftResidue (x:ZMod q) (x/(q:ℤ))=x := by
  rw [liftResidue,ZMod.val_intCast,Int.emod_add_mul_ediv]

def unitTerm (u : Term) (q : ℕ) : Term := ⟨u.positive,⟨u.progression.first/(q:ℤ),1,by decide,u.progression.length⟩⟩

theorem term_fibre_value {q : ℕ} [NeZero q] (u : Term) (hs : u.progression.step=q) (b : ZMod q) (y : ℤ) :
    u.value (liftResidue b y) = if (u.progression.first:ZMod q)=b then (unitTerm u q).value y else 0 := by
  let a := (u.progression.first : ZMod q)
  have start := liftResidue_div q u.progression.first
  change liftResidue a (u.progression.first/q)=u.progression.first at start
  have eq (j : ℕ) : u.progression.first+(j:ℤ)*u.progression.step = liftResidue a (u.progression.first/q+j) := by
    rw [hs,← start] at ⊢; rw [start]; dsimp only [liftResidue] at *; linear_combination -start
  have mem : liftResidue b y ∈ u.progression.points ↔ a=b ∧ y ∈ (unitTerm u q).progression.points := by
    constructor
    · intro h; obtain ⟨j,hj,he⟩ := mem_image.mp h
      rw [eq] at he; have e := congrArg (fun n : ℤ => (n:ZMod q)) he
      simp only [cast_liftResidue] at e
      refine ⟨e,mem_image.mpr ⟨j,hj,?_⟩⟩
      rw [e] at he; simpa [unitTerm] using liftResidue_injective b he
    · rintro ⟨e,h⟩; obtain ⟨j,hj,he⟩ := mem_image.mp h
      refine mem_image.mpr ⟨j,hj,?_⟩
      rw [eq,e]; congr 1; simpa [unitTerm] using he
  change (if u.positive then (1:ℤ) else -1)*indicator _ _=_
  by_cases h : a=b <;> by_cases hy : y ∈ (unitTerm u q).progression.points <;>
    simp only [Term.value,unitTerm,indicator,mem,h,hy,true_and,false_and,if_true,if_false,mul_zero,a] at * <;> rfl

private def residueTerms (P : ProgressionSum) {q : ℕ} (b : ZMod q) :=
  subProgressions (fun i : Fin P.length => unitTerm (P.get i) q) (univ.filter (fun i => ((P.get i).progression.first:ZMod q)=b))

private theorem residue_value (P : ProgressionSum) {q : ℕ} [NeZero q] (b : ZMod q) (y : ℤ)
    (hs : ∀ u ∈ P,u.progression.step=q) : value (residueTerms P b) y=value P (liftResidue b y) := by
  rw [residueTerms,subProgressions_value,sum_filter]
  have sum : ∑ i : Fin P.length,(P.get i).value (liftResidue b y)=_ := Fin.sum_univ_fun_getElem P (fun u => u.value (liftResidue b y))
  exact (sum_congr rfl (fun i _ => (term_fibre_value _ (hs _ (List.get_mem ..)) b y).symm)).trans sum

private theorem residue_support (P : ProgressionSum) {q : ℕ} [NeZero q] (b : ZMod q)
    (hs : ∀ u ∈ P,u.progression.step=q) :
    (activeSupport P).filter (fun n : ℤ => (n:ZMod q)=b) = (activeSupport (residueTerms P b)).image (liftResidue b) := by
  ext n
  constructor
  · intro hn; obtain ⟨hm,he⟩ := mem_filter.mp hn
    have lift := liftResidue_div q n; rw [he] at lift
    exact mem_image.mpr ⟨n/q,(mem_activeSupport ..).mpr (by rw [residue_value P b _ hs,lift]; exact (mem_activeSupport ..).mp hm),lift⟩
  · intro hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨(mem_activeSupport ..).mpr (by rw [← residue_value P b _ hs]; exact (mem_activeSupport ..).mp hi),cast_liftResidue ..⟩

theorem spectrum_active (P : ProgressionSum) (x : Torus) :
    trigPoly (activeSupport P) (fun n => (value P n:ℂ)) x = progressionSpectrum P x := by
  simp only [trigPoly_apply,progressionSpectrum]
  apply sum_subset
  · intro n hn; by_contra h; exact (mem_activeSupport ..).mp hn (value_eq_zero_outside P n (by simpa [domain] using h))
  · intro n _ hn; rw [not_ne_iff.mp (mt (mem_activeSupport ..).mpr hn)]; simp

private theorem lift_spectrum (P : ProgressionSum) {q : ℕ} [NeZero q] (b : ZMod q)
    (hs : ∀ u ∈ P,u.progression.step=q) (x : Torus) :
    ‖trigPoly ((activeSupport P).filter (fun n : ℤ => (n:ZMod q)=b)) (fun n => (value P n:ℂ)) x‖ =
      ‖progressionSpectrum (residueTerms P b) (q • x)‖ := by
  rw [residue_support P b hs,trigPoly_apply,sum_image (fun _ _ _ _ h => liftResidue_injective b h),← spectrum_active,trigPoly_apply]
  have wave (n : ℤ) : fourier (liftResidue b n) x = fourier (b.val:ℤ) x*fourier n (q • x) := by
    rw [liftResidue,fourier_add]; congr 1
    simp only [fourier_apply,mul_comm (q:ℤ),mul_zsmul,natCast_zsmul]
  simp_rw [← residue_value P b _ hs,wave]
  have heq (n : ℤ) : ((value (residueTerms P b) n:ℤ):ℂ)* (fourier (b.val:ℤ) x*fourier n (q • x)) =
      fourier (b.val:ℤ) x*(((value (residueTerms P b) n:ℤ):ℂ)*fourier n (q • x)) := by ring
  simp_rw [heq]; rw [← mul_sum,norm_mul,norm_character,one_mul]

theorem fibre_window_le (P : ProgressionSum) {q : ℕ} [NeZero q] (b : ZMod q) (t : ℝ)
    (hs : ∀ u ∈ P,u.progression.step=q) :
    (∫ x in frequencyWindow 1 t,‖progressionSpectrum (residueTerms P b) x‖ ∂torusHaar) ≤
      ∫ x in frequencyWindow q t,‖progressionSpectrum P x‖ ∂torusHaar := by
  let d (x : Torus) := q • x
  have hm : Measure.map d torusHaar = torusHaar := by
    simpa only [d,natCast_zsmul] using (Measure.measurePreserving_zsmul torusHaar (by exact_mod_cast (NeZero.ne q) : (q:ℤ) ≠ 0)).map_eq
  have vol : (∫ x in frequencyWindow 1 t,‖progressionSpectrum (residueTerms P b) x‖ ∂torusHaar)=
      ∫ x in frequencyWindow q t,‖progressionSpectrum (residueTerms P b) (d x)‖ ∂torusHaar := by
    have hset : MeasurableSet (frequencyWindow 1 t) := measurableSet_le (continuous_id.nsmul 1).norm.measurable measurable_const
    have hpre : d ⁻¹' frequencyWindow 1 t=frequencyWindow q t := by ext x; simp [frequencyWindow,d]
    calc
      _ = ∫ x in frequencyWindow 1 t,‖progressionSpectrum (residueTerms P b) x‖ ∂Measure.map d torusHaar := by rw [hm]
      _ = _ := by rw [setIntegral_map (g := d) hset (progressionSpectrum _).continuous.norm.aestronglyMeasurable (continuous_id.nsmul q).aemeasurable,hpre]
  rw [vol]
  have h := residue_window_projection b (activeSupport P) (fun n => (value P n:ℂ)) t
  simpa only [lift_spectrum P b hs,spectrum_active] using h

/-- The remaining estimate for the asymptotic conjecture with all
terms ordinary signed intervals, on the arc centred at zero. -/
def IntervalWindowLower : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ (P : ProgressionSum) (t : ℝ), P.length ≤ k → 1 ≤ t →
    (∀ u ∈ P,u.progression.step=1) →
    sharpConstant*max 0 (log ((activeSupport P).card/t))-C ≤
      ∫ x in frequencyWindow 1 t, ‖progressionSpectrum P x‖ ∂torusHaar

theorem commonStep_of_intervals (h : IntervalWindowLower) : CommonStepWindowLower := by
  classical
  intro k; obtain ⟨C,hC⟩ := h k
  refine ⟨sharpConstant*log ((k:ℝ)+1)+max C 0,?_⟩
  intro P q t hP hq ht hs
  letI : NeZero q := ⟨hq.ne'⟩
  let S := activeSupport P
  let I := univ.image (fun i : Fin P.length => ((P.get i).progression.first:ZMod q))
  let n (b : ZMod q) := (activeSupport (residueTerms P b)).card
  have htn : (0:ℝ) < t := zero_lt_one.trans_le ht
  have hk₀ := Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have hD : 0 ≤ sharpConstant*log ((k:ℝ)+1)+max C 0 := add_nonneg (mul_nonneg sharpConstant_pos.le hk₀) (le_max_right ..)
  by_cases small : (S.card:ℝ) ≤ t
  · have hl := Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) htn.le) ((div_le_one htn).mpr small)
    change sharpConstant*max 0 (log ((S.card:ℝ)/t))-_ ≤ _
    rw [max_eq_left hl,mul_zero]; exact (sub_nonpos.mpr hD).trans (integral_nonneg fun _ => norm_nonneg _)
  have hmaps (x : ℤ) (hx : x ∈ S) : (x:ZMod q) ∈ I := by
    apply Classical.byContradiction
    intro hn
    have hzero (i : Fin P.length) : (P.get i).value x=0 := by
      have hlbl : ((P.get i).progression.first:ZMod q) ≠ (x:ZMod q) := fun he => hn (mem_image.mpr ⟨i,mem_univ _,he⟩)
      have H := term_fibre_value (P.get i) (hs _ (List.get_mem ..)) (x:ZMod q) (x/q)
      rw [liftResidue_div,if_neg hlbl] at H; exact H
    have eq : (∑ i : Fin P.length,(P.get i).value x)=value P x := Fin.sum_univ_fun_getElem P (fun u => u.value x)
    exact (mem_activeSupport ..).mp hx (eq.symm.trans (sum_eq_zero (fun i _ => hzero i)))
  have htot : ∑ b ∈ I,n b=S.card := by
    have e := sum_fiberwise_of_maps_to (s := S) (t := I) (g := fun n : ℤ => (n:ZMod q)) hmaps (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_one] at e
    apply Eq.trans _ e
    apply sum_congr rfl; intro b _
    change n b = ((activeSupport P).filter _).card
    rw [residue_support P b hs,card_image_of_injective _ (liftResidue_injective b)]
  have positive : 0 < S.card := Nat.cast_pos.mp (htn.trans (lt_of_not_ge small))
  have hI : I.Nonempty := by obtain ⟨x,hx⟩ := card_pos.mp positive; exact ⟨_,hmaps x hx⟩
  obtain ⟨b,hb,hmax⟩ := I.exists_max_image n hI
  have len : I.card ≤ k := card_image_le.trans ((by simp : (univ : Finset (Fin P.length)).card=P.length).le.trans hP)
  have card : S.card ≤ k*n b := by rw [← htot]; exact (sum_le_sum (fun j hj => hmax j hj)).trans (by simpa using Nat.mul_le_mul_right (n b) len)
  have lg := card_log_class_bound htn (htn.trans (lt_of_not_ge small)) (Nat.cast_nonneg k) (Nat.cast_nonneg (n b))
    (show (S.card:ℝ) ≤ t+(k:ℝ)*(n b:ℝ) by
      have hh : (S.card:ℝ) ≤ (k:ℝ)*(n b:ℝ) := by exact_mod_cast card
      linarith)
  have hlen : (residueTerms P b).length ≤ k := by rw [residueTerms,subProgressions_length]; exact (card_le_card (filter_subset ..)).trans (by simpa using hP)
  have hstep (u) (hu : u ∈ residueTerms P b) : u.progression.step=1 := by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu; rfl
  have low := (hC _ t hlen ht hstep).trans (fibre_window_le P b t hs)
  change sharpConstant*max 0 (log ((S.card:ℝ)/t))-_ ≤ _
  rw [max_eq_right (log_nonneg ((one_le_div htn).mpr (lt_of_not_ge small).le))]
  change sharpConstant*max 0 (log ((n b:ℝ)/t))-C ≤ _ at low
  linarith only [low,mul_le_mul_of_nonneg_left lg sharpConstant_pos.le,le_max_left C 0]

theorem strongLittlewood_of_intervals (gr : PrimeGreenRuzsa) (h : IntervalWindowLower) : StrongAsymptotic :=
  strongLittlewood_of_commonStep gr (commonStep_of_intervals h)

end Littlewood
