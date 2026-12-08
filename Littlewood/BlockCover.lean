module

public import Littlewood.BlockExtension
public import Littlewood.Overlap

@[expose] public section

/-! Count the exceptional lattice blocks of the deterministic inverse proof
and choose, on every other block, a point avoiding both the residual set
and all progressions with a sparse intersection. -/
noncomputable section
open Finset
namespace Littlewood

def latticeBlock (q H : ℕ) (hq : 0 < q) (y : ℤ) : AP := ⟨y,q,hq,H⟩

theorem pos_at_start {q H : ℕ} (hq : 0 < q) (x : ℤ) :
    blockPos q H (blockStart q H x) = 0 := by
  rw [blockStart,sub_eq_add_neg,← neg_mul,blockPos_add hq]; simp

theorem start_on_block {q H : ℕ} (hq : 0 < q) (y : ℤ) (hy : blockPos q H y = 0)
    (x : ℤ) (hx : x ∈ (latticeBlock q H hq y).points) : blockStart q H x = y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hl : i < H := mem_range.mp hi
  change blockStart q H (y+(i:ℤ)*q) = y
  simp [blockStart,blockPos_add hq,hy,Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hl : (i:ℤ) < H)]

theorem in_start_block {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (x : ℤ) :
    x ∈ (latticeBlock q H hq (blockStart q H x)).points := by
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  have hm : 0 ≤ blockPos q H x := Int.emod_nonneg _ hp.ne'
  have hl : blockPos q H x < H := Int.emod_lt_of_pos _ hp
  apply mem_image.mpr; exact ⟨(blockPos q H x).toNat,mem_range.mpr (by change _ < H; omega),by
    change blockStart q H x+((blockPos q H x).toNat:ℤ)*q = x
    rw [Int.toNat_of_nonneg hm,blockStart]; abel⟩

/-- A block is exceptional if it contains a specified change or at least
half a block of error points. Every other block has a point outside X and
all sparse progressions. The displayed size bound also covers all its points. -/
theorem exceptional_block_cover {q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (X J : Finset ℤ) (P : List AP) (hscale : 8*P.length ≤ H)
    (hsparse : ∀ p ∈ P, (8*(P.length+1):ℝ)*q < (q.lcm p.step:ℕ)) :
    ∃ V : Finset ℤ,
      H*V.card ≤ H*J.card+2*X.card ∧
      (∀ x ∈ J, blockStart q H x ∈ V) ∧
      (∀ y : ℤ, blockPos q H y = 0 → y ∉ V → ∃ x ∈ (latticeBlock q H hq y).points,
        x ∉ X ∧ ∀ p ∈ P, x ∉ p.points) ∧
      (V.biUnion (fun y => (latticeBlock q H hq y).points)).card ≤ H*J.card+2*X.card := by
  classical
  let b (y : ℤ) := (latticeBlock q H hq y).points
  let candidates := X.image (blockStart q H)
  let heavy := candidates.filter (fun y => H ≤ 2*(b y ∩ X).card)
  let jumps := J.image (blockStart q H)
  let V := heavy ∪ jumps
  have mass : ∑ y ∈ heavy, (b y ∩ X).card ≤ X.card := by
    have inj := card_le_card_of_injOn (s := heavy.sigma (fun y => b y ∩ X)) (t := X) (fun p => p.2)
      (fun p hp => (mem_inter.mp (mem_sigma.mp hp).2).2) (by
        rintro ⟨y,x⟩ hp ⟨w,z⟩ hp' hh
        change x = z at hh; subst z
        have st (y : ℤ) (hy : y ∈ heavy) (hx : x ∈ b y ∩ X) : blockStart q H x = y := by
          obtain ⟨j,_,eq⟩ := mem_image.mp (mem_filter.mp hy).1
          subst y; exact start_on_block hq _ (pos_at_start hq _) x (mem_inter.mp hx).1
        have h := (st y (mem_sigma.mp hp).1 (mem_sigma.mp hp).2).symm.trans (st w (mem_sigma.mp hp').1 (mem_sigma.mp hp').2)
        subst w; rfl)
    simpa using inj
  have count := sum_le_sum (s := heavy) (fun y hy => (mem_filter.mp hy).2)
  change (∑ _ ∈ heavy, H) ≤ ∑ y ∈ heavy, 2*(b y ∩ X).card at count
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at count
  have hV : H*V.card ≤ H*J.card+2*X.card := by
    have hcount := Nat.mul_le_mul_left H ((card_union_le heavy jumps).trans (Nat.add_le_add_left (card_image_le (s := J)) _))
    change H*V.card ≤ _ at hcount
    linarith only [hcount,count,mass]
  refine ⟨V,hV,fun x hx => mem_union_right _ (mem_image_of_mem _ hx),?_,?_⟩
  · intro y hy hout
    have hn : H > 2*(b y ∩ X).card := by
      by_contra! h
      have hn := card_pos.mp (show 0 < (b y ∩ X).card by omega)
      obtain ⟨x,hx⟩ := hn; obtain ⟨hb,hx⟩ := mem_inter.mp hx
      exact hout (mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,start_on_block hq y hy x hb⟩,h⟩))
    have hb : (b y).card = H := AP.card_points _
    let U := P.toFinset.biUnion (fun p => b y ∩ p.points)
    have sparse (p : AP) (hp : p ∈ P.toFinset) : ((b y ∩ p.points).card:ℝ) ≤ H/(8*(P.length+1:ℝ))+1 :=
      sparse_intersection (latticeBlock q H hq y) p (by positivity : (0:ℝ) < 8*(P.length+1:ℝ)) (hsparse p (List.mem_toFinset.mp hp))
    have hu := sum_le_sum sparse
    have hlen : (P.toFinset.card:ℝ) ≤ P.length := by exact_mod_cast List.toFinset_card_le P
    simp only [sum_const,nsmul_eq_mul] at hu
    have hU : (U.card:ℝ) ≤ ∑ p ∈ P.toFinset, ((b y ∩ p.points).card:ℝ) := by exact_mod_cast card_biUnion_le
    have hf : 0 ≤ (H:ℝ)/(8*(P.length+1:ℝ))+1 := by positivity
    have h₁ := mul_le_mul_of_nonneg_right hlen hf
    have h₂ : (P.length:ℝ)*(H/(8*(P.length+1:ℝ))) ≤ H/8 := by
      rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [show 0 ≤ (H:ℝ) by positivity]
    have hl : (8:ℝ)*P.length ≤ H := by exact_mod_cast hscale
    have hsmall : (U.card:ℝ) ≤ H/4 := by linarith only [hU,hu,h₁,h₂,hl]
    have hx : (2:ℝ)*(b y ∩ X).card < H := by exact_mod_cast hn
    have hlt : ((b y ∩ X) ∪ U).card < (b y).card := by
      rw [hb]; apply lt_of_le_of_lt (card_union_le ..)
      exact_mod_cast (show ((b y ∩ X).card:ℝ)+(U.card:ℝ) < H by linarith)
    obtain ⟨x,hb',hmissing⟩ := exists_mem_not_mem_of_card_lt_card hlt
    refine ⟨x,hb',fun he => hmissing (mem_union_left _ (mem_inter.mpr ⟨hb',he⟩)),?_⟩
    intro p hp hit
    exact hmissing (mem_union_right _ (mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,mem_inter.mpr ⟨hb',hit⟩⟩))
  · apply le_trans card_biUnion_le
    simpa [AP.card_points,latticeBlock,Nat.mul_comm] using hV

end Littlewood
