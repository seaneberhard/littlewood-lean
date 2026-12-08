module

public import Littlewood.ClassGeometry

@[expose] public section

/-! A rank-k thick progression has doubling constant at most 2^(k+1).
There is no properness or injectivity hypothesis on its parametrization. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Littlewood
namespace ThickProgression

private def Cover (S : Set Torus) (k : ℕ) : Prop :=
  ∃ F : Finset Torus, F.card ≤ k ∧ S+S ⊆ (F:Set Torus)+S

private theorem cover_add {A B : Set Torus} {k l : ℕ} (hA : Cover A k) (hB : Cover B l) :
    Cover (A+B) (k*l) := by
  obtain ⟨F,hF,hA⟩ := hA
  obtain ⟨G,hG,hB⟩ := hB
  refine ⟨F+G,Finset.card_add_le.trans (Nat.mul_le_mul hF hG),?_⟩
  rw [Finset.coe_add]
  calc
    (A+B)+(A+B) = (A+A)+(B+B) := by rw [add_add_add_comm]
    _ ⊆ ((F:Set Torus)+A)+((G:Set Torus)+B) := add_subset_add hA hB
    _ = _ := by rw [add_add_add_comm]

private theorem cover_interval {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (φ : G →+ Torus) (L : G) : Cover (φ '' Icc (-L) L) 2 := by
  refine ⟨{φ (-L),φ L},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  rintro x ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  by_cases h : a+b ≤ 0
  · refine ⟨φ (-L),by simp,φ (a+b+L),⟨a+b+L,⟨?_,?_⟩,rfl⟩,?_⟩
    · have := add_le_add ha.1 hb.1; simpa only [neg_add_cancel_right] using (add_le_add_left this L)
    · simpa using add_le_add_left h L
    · rw [map_neg,map_add,map_add]; abel_nf
  · refine ⟨φ L,by simp,φ (a+b-L),⟨a+b-L,⟨?_,?_⟩,rfl⟩,?_⟩
    · simpa using sub_le_sub_right (le_of_not_ge h) L
    · have := add_le_add ha.2 hb.2; simpa using sub_le_sub_right this L
    · rw [map_sub,map_add]; abel_nf

private theorem cover_offsets (s : List (Torus × ℕ)) : Cover (offsets s:Set Torus) (2^s.length) := by
  induction s with
  | nil => exact ⟨{0},by simp,by simp [offsets]⟩
  | cons p s ih =>
    obtain ⟨θ,L⟩ := p
    let φ : ℤ →+ Torus := {toFun := fun i => i • θ, map_zero' := zero_zsmul _, map_add' := fun x y => add_zsmul _ _ _}
    have h := cover_add (cover_interval φ (L:ℤ)) ih
    simpa [φ,offsets,Finset.coe_add,Finset.coe_image,pow_succ,mul_comm] using h

theorem double_cover (Q : ThickProgression) :
    ∃ F : Finset Torus, F.card ≤ 2^(Q.steps.length+1) ∧ Q.carrier+Q.carrier ⊆ (F:Set Torus)+Q.carrier := by
  let φ : ℝ →+ Torus :=
    { toFun := fun x => (x : Torus), map_zero' := AddCircle.coe_zero 1, map_add' := AddCircle.coe_add 1 }
  have hφ : (φ : ℝ → Torus) = fun x : ℝ => (x : Torus) := rfl
  simpa only [Cover,carrier,hφ,pow_succ,mul_comm] using cover_add (cover_interval φ Q.radius) (cover_offsets Q.steps)

theorem translate_volume (a : Torus) (S : Set Torus) :
    torusHaar.real ((fun x => a+x) '' S) = torusHaar.real S := by
  exact congrArg ENNReal.toReal (measure_vadd torusHaar a S)

theorem finite_translates_volume (F : Finset Torus) (S : Set Torus) :
    torusHaar.real ((F:Set Torus)+S) ≤ F.card*torusHaar.real S := by
  have he : (F:Set Torus)+S = ⋃ a ∈ F, (fun x => a+x) '' S := by
    ext x; simp only [mem_iUnion,mem_add,mem_image,Finset.mem_coe]; constructor <;> rintro ⟨a,ha,b,hb,e⟩ <;> exact ⟨a,ha,b,hb,e⟩
  rw [he]
  exact (measureReal_biUnion_finset_le (μ := torusHaar) F _).trans_eq (by simp only [translate_volume,Finset.sum_const,nsmul_eq_mul])

theorem doubling (Q : ThickProgression) :
    torusHaar.real (Q.carrier+Q.carrier) ≤ 2^(Q.steps.length+1)*torusHaar.real Q.carrier := by
  obtain ⟨F,hF,h⟩ := Q.double_cover
  exact (measureReal_mono h).trans ((finite_translates_volume F _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hF) measureReal_nonneg))

private theorem offset_neg (s : List (Torus × ℕ)) {x : Torus} (h : x ∈ offsets s) : -x ∈ offsets s := by
  induction s generalizing x with
  | nil => simpa [offsets] using h
  | cons p s ih =>
    obtain ⟨θ,L⟩ := p
    obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_add.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hneg : -i ∈ Finset.Icc (-(L:ℤ)) L := by rw [Finset.mem_Icc] at hi ⊢; constructor <;> omega
    exact Finset.mem_add.mpr ⟨(-i) • θ,Finset.mem_image.mpr ⟨-i,hneg,rfl⟩,-w,ih hw,by simp [add_comm]⟩

theorem neg_mem {Q : ThickProgression} {x : Torus} (hx : x ∈ Q.carrier) : -x ∈ Q.carrier := by
  obtain ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩ := hx
  refine ⟨((-a:ℝ):Torus),⟨-a,⟨by linarith [ha.2],by linarith [ha.1]⟩,rfl⟩,-b,offset_neg _ hb,?_⟩
  simp [add_comm]

theorem sub_carriers (P Q : ThickProgression) : P.carrier-Q.carrier = P.carrier+Q.carrier := by
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩
  · exact ⟨a,ha,-b,neg_mem hb,(sub_eq_add_neg a b).symm⟩
  · exact ⟨a,ha,-b,neg_mem hb,sub_neg_eq_add _ _⟩

end ThickProgression
end Littlewood
