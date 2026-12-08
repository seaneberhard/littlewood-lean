module

public import Littlewood.PeriodDiameter
public import Littlewood.PopularPeriods

@[expose] public section

/-! Counting lifts of short sums modulo the diameter of a normalized set
of periods in the integers. -/
noncomputable section
open Finset
open scoped Pointwise
namespace Littlewood

def reducePeriods (M : ℕ) (S : Finset ℤ) : Finset (ZMod M) := S.image (Int.castAddHom _)

theorem reduce_iterates (M k : ℕ) (E : Finset ℤ) :
    reducePeriods M (k • (E-E)) = k • (reducePeriods M E-reducePeriods M E) := by
  simp only [reducePeriods,Finset.image_nsmul]; congr 1
  exact Finset.image_image₂_distrib (fun a b : ℤ => map_sub (Int.castAddHom (ZMod M)) a b)

/-- Distinct residue classes each have at least b−k+1 lifts in the larger
sumset, since the diameter M itself is a single difference. -/
theorem quotient_period_packing (M : ℕ) (hM : 0 < M) (E : Finset ℤ) (h0 : 0 ∈ E) (hmax : (M:ℤ) ∈ E)
    {k b : ℕ} (hk : k ≤ b) :
    ((k • (reducePeriods M E-reducePeriods M E)).card)*(b-k+1) ≤ (b • (E-E)).card := by
  classical
  let D := E-E
  let R := k • (reducePeriods M E-reducePeriods M E)
  have hD : 0 ∈ D := mem_sub.mpr ⟨0,h0,0,h0,sub_zero _⟩
  have hMD : (M:ℤ) ∈ D := mem_sub.mpr ⟨_,hmax,0,h0,sub_zero _⟩
  have hrep (y : ZMod M) (hy : y ∈ R) : ∃ a ∈ k • D, (a:ZMod M) = y := by
    change y ∈ k • (reducePeriods M E-reducePeriods M E) at hy
    rw [← reduce_iterates] at hy; exact Finset.mem_image.mp hy
  let rep (y : ZMod M) := if h : y ∈ R then (hrep y h).choose else 0
  have spec (y : ZMod M) (hy : y ∈ R) : rep y ∈ k • D ∧ (rep y:ZMod M) = y := by
    simpa only [rep,dif_pos hy] using (hrep y hy).choose_spec
  let lift (p : ZMod M × ℕ) := rep p.1+(p.2:ℤ)*M
  have hin (u : ZMod M × ℕ) (hu : u ∈ R ×ˢ range (b-k+1)) : lift u ∈ b • D := by
    rcases mem_product.mp hu with ⟨hy,hi⟩
    have h := mem_range.mp hi
    apply Finset.nsmul_subset_nsmul_right hD (by omega : k+u.2 ≤ b)
    rw [add_nsmul]
    exact add_mem_add (spec _ hy).1 (by simpa only [nsmul_eq_mul] using nsmul_mem_nsmul (n := u.2) hMD)
  have hinj : ((R ×ˢ range (b-k+1) : Finset (ZMod M × ℕ)) : Set _).InjOn lift := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have hx' := (spec x (mem_product.mp hx).1).2
    have hy' := (spec y (mem_product.mp hy).1).2
    change rep x+(i:ℤ)*M = rep y+(j:ℤ)*M at he
    have hxy := congrArg (fun n : ℤ => (n:ZMod M)) he
    push_cast at hxy
    simp only [ZMod.natCast_self,mul_zero,add_zero,hx',hy'] at hxy
    subst y
    have hij := add_left_cancel he
    have hM' : (M:ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact Prod.ext rfl (by exact_mod_cast mul_right_cancel₀ hM' hij)
  simpa [R,D] using card_le_card_of_injOn lift hin hinj

/-- The normalized diameter is bounded once the large sumset and the
density of periods force saturation in the cyclic quotient. -/
theorem normalized_period_diameter (M : ℕ) [NeZero M] (E : Finset ℤ) (h0 : 0 ∈ E) (hmax : (M:ℤ) ∈ E)
    (hgen : AddSubgroup.closure ((reducePeriods M E : Finset (ZMod M)) : Set (ZMod M)) = ⊤)
    {j b : ℕ} (hj : 3*j ≤ b)
    (hsize : (b • (E-E)).card < (1+j*(reducePeriods M E).card)*(b-3*j+1)) :
    (3*j) • (reducePeriods M E-reducePeriods M E) = univ ∧ M*(b-3*j+1) ≤ (b • (E-E)).card := by
  have hp := quotient_period_packing M (NeZero.pos M) E h0 hmax hj
  have hsmall := Nat.lt_of_mul_lt_mul_right (hp.trans_lt hsize)
  have hall := difference_ball_saturates (reducePeriods M E) (by exact mem_image.mpr ⟨0,h0,by simp⟩) j hsmall
  have he : (3*j) • (reducePeriods M E-reducePeriods M E) = univ :=
    eq_univ_of_forall fun x => hall x (by rw [hgen]; trivial)
  exact ⟨he,by simpa only [he,card_univ,ZMod.card] using hp⟩

end Littlewood
