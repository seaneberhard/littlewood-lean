module

public import Littlewood.FiniteRigidity
public import Littlewood.APGeometry

@[expose] public section

/-! Lifting the two surviving opposite residue jumps in Lemma 2.25.
The inverse Fourier norm threshold produces a genuinely signed or
alternating arithmetic progression on the integers. -/
noncomputable section
open Finset
namespace Littlewood

/-- A sign or alternating sign along consecutive indices of a progression. -/
def AP.modulated (p : AP) (ε u : ℤ) (x : ℤ) :=
  if x ∈ p.points then ε*u^((x-p.first)/(p.step:ℤ)).toNat else 0

private theorem subgroup_period {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N)) :
    ∃ d : ℕ,0<d ∧ ∀ x : ℤ,(x:ZMod N) ∈ H ↔ (d:ℤ) ∣ x := by
  let J := H.comap (Int.castAddHom (ZMod N))
  obtain ⟨⟨a, haJ⟩, gen⟩ := Int.subgroup_cyclic J
  have ha : J = AddSubgroup.zmultiples a := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := gen ⟨x, hx⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact J.zsmul_mem haJ k
  have mem (x : ℤ) : (x:ZMod N) ∈ H ↔ (a.natAbs:ℤ) ∣ x := by
    change x ∈ J ↔ _; rw [ha,← Int.zmultiples_natAbs a,Int.mem_zmultiples_iff]
  have hn := (mem (N:ℤ)).mp (by simpa using H.zero_mem)
  have hd : 0<a.natAbs := by
    apply Nat.pos_of_ne_zero; intro e
    rw [e] at hn; exact (show (N:ℤ) ≠ 0 from by exact_mod_cast NeZero.ne N) (by simpa using hn)
  exact ⟨a.natAbs,hd,mem⟩

/-- Restrict the periodic extension of a small-norm nonzero integer
residue vector to any integer interval. -/
theorem rigid_residue_interval {N : ℕ} [NeZero N] (v : ZMod N → ℤ) (hv : v ≠ 0)
    (hM : cyclicNorm v < 9/8) (lo hi : ℤ) :
    ∃ (p : AP) (ε u : ℤ),|ε|=1 ∧ |u|=1 ∧ ∀ x : ℤ,
      (if lo ≤ x ∧ x<hi then v (x:ZMod N) else 0)=p.modulated ε u x := by
  obtain ⟨H,b,e,ψ,he,_,hu,hm,on,off⟩ := cyclic_rigidity v hv hM
  obtain ⟨d,hd,mem⟩ := subgroup_period H
  let a : ℤ := b.val
  have ab : (a:ZMod N)=b := by simp [a]
  let p := AP.segment d hd a lo hi
  have step : p.step=d := AP.segment_step ..
  have hD : ((d:ℤ):ZMod N) ∈ H := (mem d).mpr dvd_rfl
  let g : H := ⟨((d:ℤ):ZMod N),hD⟩
  have iffmem (x : ℤ) : ((x:ZMod N)-b) ∈ H ↔ (d:ℤ) ∣ x-a := by simpa [ab] using mem (x-a)
  have outside (x : ℤ) (hx : x ∉ p.points) : (if lo ≤ x ∧ x<hi then v (x:ZMod N) else 0)=0 := by
    split_ifs with bounds
    · have no : ((x:ZMod N)-b) ∉ H := fun h => hx ((AP.mem_segment ..).mpr ⟨bounds.1,bounds.2,(iffmem _).mp h⟩)
      simpa using off _ no
    · rfl
  by_cases empty : p.length=0
  · refine ⟨p,1,1,by norm_num,by norm_num,?_⟩
    intro x; have hx : x ∉ p.points := by simp [AP.points,empty]
    simpa only [AP.modulated,if_neg hx] using outside x hx
  have hf : p.first ∈ p.points := mem_image.mpr ⟨0,mem_range.mpr (Nat.pos_of_ne_zero empty),by simp⟩
  let b₀ : H := ⟨(p.first:ZMod N)-b,(iffmem _).mpr ((AP.mem_segment ..).mp hf).2.2⟩
  let ε := e*ψ b₀
  let u := ψ g
  have char (k : ℕ) : ψ (k • g)=u^k := by
    induction k with
    | zero => simp_all [u]
    | succ k ih => rw [succ_nsmul,hm,ih,pow_succ]
  refine ⟨p,ε,u,by rw [show ε=e*ψ b₀ from rfl,abs_mul,he,hu,one_mul],hu _,?_⟩
  intro x
  by_cases hx : x ∈ p.points
  · obtain ⟨hl,hr,_⟩ := (AP.mem_segment ..).mp hx
    rw [if_pos ⟨hl,hr⟩,AP.modulated,if_pos hx]
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    rw [step,add_sub_cancel_left,Int.mul_ediv_cancel _ (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0),Int.toNat_natCast]
    have eq : ((p.first+(k:ℤ)*d:ℤ):ZMod N)=b+((b₀+k • g:H):ZMod N) := by
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,b₀,g,nsmul_eq_mul]; abel
    rw [eq,on,hm,char]; exact (mul_assoc ..).symm
  · simpa only [AP.modulated,if_neg hx] using outside x hx

end Littlewood
