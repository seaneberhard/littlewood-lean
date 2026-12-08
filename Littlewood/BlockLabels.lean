module

public import Littlewood.BlockCover
public import Littlewood.IntegerRuns

@[expose] public section

/-! Stability of the integer labels chosen on clean blocks in the proof of
Lemma 2.20. The smooth component is controlled on two neighboring blocks
and on a string of exceptional blocks. -/
noncomputable section
open Finset
namespace Littlewood

private theorem start_translate_blocks {q H : ℕ} (hq : 0 < q) {y : ℤ} (hy : blockPos q H y = 0) (n : ℕ) :
    blockPos q H (y-(n:ℤ)*(H*q)) = 0 := by
  rw [show y-(n:ℤ)*(H*q) = y+(-(n:ℤ)*H)*q by ring,blockPos_add hq,hy,zero_add]; simp

private theorem between_blocks {q H : ℕ} (hq : 0 < q) {x z y : ℤ} (n : ℕ)
    (hx : x ∈ (latticeBlock q H hq y).points) (hz : z ∈ (latticeBlock q H hq (y-(n:ℤ)*(H*q))).points) :
    ∃ j : ℤ, x = z+j*q ∧ |j| ≤ ((n:ℤ)+1)*H := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have hi' : (i:ℤ) < H := by exact_mod_cast mem_range.mp hi
  have hl' : (l:ℤ) < H := by exact_mod_cast mem_range.mp hl
  change ∃ j : ℤ, y+(i:ℤ)*q = y-(n:ℤ)*(H*q)+(l:ℤ)*q+j*q ∧ _
  refine ⟨(n:ℤ)*H+i-l,by ring,?_⟩
  have hn : 0 ≤ (n:ℤ)*H := by positivity
  rw [abs_le]; constructor <;> linarith

private theorem constant_on_block (v : ℤ → ℝ) {q H : ℕ} (hq : 0 < q) (V J : Finset ℤ)
    (hc : ∀ x ∉ J, v x = v (x-q)) (hJ : ∀ x ∈ J, blockStart q H x ∈ V)
    {y : ℤ} (hy : blockPos q H y = 0) (hV : y ∉ V) {x : ℤ} (hx : x ∈ (latticeBlock q H hq y).points) :
    v x = v y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  change i ∈ range H at hi; change v (y+(i:ℤ)*q) = v y
  clear hx
  induction i with
  | zero => simp
  | succ i ih =>
    let z := y+((i+1:ℕ):ℤ)*q
    have hz : z ∈ (latticeBlock q H hq y).points := mem_image.mpr ⟨i+1,hi,rfl⟩
    have hj : z ∉ J := fun hh => hV (start_on_block hq y hy z hz ▸ hJ z hh)
    have he : z-(q:ℤ) = y+(i:ℤ)*q := by dsimp [z]; push_cast; ring
    rw [show v (y+((i+1:ℕ):ℤ)*q) = v (z-q) from hc z hj,he]; exact ih (mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hi)))

/-- Given one sample point on each clean block where the residual is small
and the sparse components vanish, produce the integer base term. -/
theorem stable_block_base {q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (a : Coefficients) (f v : ℤ → ℝ) (V J : Finset ℤ) {M K : ℝ}
    (hv : ∀ x, |v x| ≤ M) (hc : ∀ x ∉ J, v x = v (x-q)) (hJ : ∀ x ∈ J, blockStart q H x ∈ V)
    (localOsc : ∀ x j : ℤ, |j| ≤ 2*H → |f (x+j*q)-f x| ≤ 1/16)
    (chainOsc : ∀ x j : ℤ, |j| ≤ ((V.card:ℤ)+2)*H → |f (x+j*q)-f x| ≤ K)
    (sample : ∀ y : ℤ, blockPos q H y = 0 → y ∉ V → ∃ x ∈ (latticeBlock q H hq y).points,
      |(a x:ℝ)-(f x+v x)| ≤ 1/16) :
    ∃ P : ProgressionSum, P.length ≤ ⌈K+2*M+1⌉₊*V.card ∧ (∀ p ∈ P, p.progression.step = q) ∧
      (∀ x : ℤ, blockStart q H x ∉ V → |(value P x:ℝ)-(f x+v x)| ≤ 1/8) ∧
      ∀ x : ℤ, |(value P x:ℝ)-(f x+v x)| ≤ K+2*M+1/16 := by
  classical
  let clean (y : ℤ) := blockPos q H y = 0 ∧ y ∉ V
  let t (y : ℤ) := if h : clean y then (sample y h.1 h.2).choose else 0
  have chosen (y : ℤ) (hy : clean y) : t y ∈ (latticeBlock q H hq y).points ∧ |(a (t y):ℝ)-(f (t y)+v (t y))| ≤ 1/16 := by
    simpa [t,hy] using (sample y hy.1 hy.2).choose_spec
  let g := Finsupp.onFinset (a.support.image (blockStart q H)) (fun y => if clean y then a (t y) else 0) (by
    intro y hn; by_cases hy : clean y
    · exact mem_image.mpr ⟨t y,Finsupp.mem_support_iff.mpr (by simpa [hy] using hn),start_on_block hq y hy.1 _ (chosen y hy).1⟩
    · exact False.elim (hn (if_neg hy)))
  have gv (y : ℤ) (hy : clean y) : g y = a (t y) := by simp [g,hy]
  let A := ⌈K+2*M+1⌉₊
  let s := (H:ℤ)*q
  have hs : 0 < s := by dsimp [s]; positivity
  have smooth {y : ℤ} {n : ℕ} (hn : n ≤ V.card+1) (hg : clean (y-(n:ℤ)*s))
      {x : ℤ} (hx : x ∈ (latticeBlock q H hq y).points) :
      |(g (y-(n:ℤ)*s):ℝ)-(f x+v x)| ≤ K+2*M+1/16 := by
    let z := t (y-(n:ℤ)*s)
    obtain ⟨j,hxz,hj⟩ := between_blocks hq n hx (chosen _ hg).1
    have hl : |j| ≤ ((V.card:ℤ)+2)*H := hj.trans (Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg H))
    have hF := chainOsc z j hl; rw [← hxz] at hF
    have hZ := (chosen _ hg).2
    rw [gv _ hg]; change |(a z:ℝ)-(f x+v x)| ≤ _
    obtain ⟨l₁,u₁⟩ := abs_le.mp hF; obtain ⟨l₂,u₂⟩ := abs_le.mp hZ
    obtain ⟨l₃,u₃⟩ := abs_le.mp (hv x); obtain ⟨l₄,u₄⟩ := abs_le.mp (hv z)
    change _ ≤ (a z:ℝ)-(f z+v z) at l₂; change (a z:ℝ)-(f z+v z) ≤ _ at u₂
    rw [abs_le]; constructor <;> linarith
  have adj (y : ℤ) (hy : blockPos q H y = 0) (hV : y ∉ V) (hV' : y-s ∉ V) : g y = g (y-s) := by
    have hy₀ : clean y := ⟨hy,hV⟩
    have hy₁ : clean (y-s) := ⟨by simpa [s] using start_translate_blocks hq hy 1,hV'⟩
    let x := t y
    let z := t (y-s)
    obtain ⟨j,he,hj⟩ := between_blocks (x := x) (z := z) hq 1 (chosen y hy₀).1 (by simpa [s] using (chosen (y-s) hy₁).1)
    have hl := localOsc z j (by simpa using hj); rw [← he] at hl
    have hyJ : y ∉ J := fun h => hV (by simpa [blockStart,hy] using hJ y h)
    have hin : y-(q:ℤ) ∈ (latticeBlock q H hq (y-s)).points := by
      apply mem_image.mpr; refine ⟨H-1,mem_range.mpr (by change H-1 < H; omega),?_⟩
      change y-s+((H-1:ℕ):ℤ)*q = y-q; rw [Nat.cast_sub (by omega : 1 ≤ H)]; dsimp [s]; ring
    have h₁ := constant_on_block v hq V J hc hJ hy hV (chosen y hy₀).1
    have h₂ := constant_on_block v hq V J hc hJ hy₁.1 hV' (chosen (y-s) hy₁).1
    have h₃ := constant_on_block v hq V J hc hJ hy₁.1 hV' hin
    have hv' : v x = v z := h₁.trans ((hc y hyJ).trans (h₃.trans h₂.symm))
    have ea := (chosen _ hy₀).2; have eb := (chosen _ hy₁).2
    change |(a x:ℝ)-(f x+v x)| ≤ _ at ea; change |(a z:ℝ)-(f z+v z)| ≤ _ at eb
    rw [hv'] at ea
    obtain ⟨a₁,a₂⟩ := abs_le.mp ea; obtain ⟨b₁,b₂⟩ := abs_le.mp eb; obtain ⟨u₁,u₂⟩ := abs_le.mp hl
    have hsmall : |((a x-a z:ℤ):ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
    have heq : a x = a z := by have h : |a x-a z| < (1:ℤ) := by exact_mod_cast hsmall
                               obtain ⟨_,_⟩ := abs_lt.mp h; omega
    simpa only [gv _ hy₀,gv _ hy₁] using heq
  have gap (y : ℤ) (hy : blockPos q H y = 0) (hV : y ∉ V) (n : ℕ) (hn : n ≤ V.card+1) (hV' : y-(n:ℤ)*s ∉ V) :
      (g y-g (y-(n:ℤ)*s)).natAbs ≤ A := by
    have c₀ : clean y := ⟨hy,hV⟩
    have c₁ : clean (y-(n:ℤ)*s) := ⟨start_translate_blocks hq hy n,hV'⟩
    have h := smooth hn c₁ (chosen _ c₀).1
    have u := (chosen _ c₀).2
    rw [gv y c₀]
    have hab : |(a (t y):ℝ)-(g (y-(n:ℤ)*s):ℝ)| ≤ K+2*M+1 := by
      obtain ⟨l₁,u₁⟩ := abs_le.mp h; obtain ⟨l₂,u₂⟩ := abs_le.mp u; rw [abs_le]; constructor <;> linarith
    have ha : |a (t y)-g (y-(n:ℤ)*s)| ≤ (A:ℤ) := by exact_mod_cast hab.trans (Nat.le_ceil _)
    exact_mod_cast (Int.natCast_natAbs _ ▸ ha : ((a (t y)-g (y-(n:ℤ)*s)).natAbs:ℤ) ≤ A)
  obtain ⟨P,hP,hstep,hval⟩ := extend_block_labels g V hq hH A adj gap
  refine ⟨P,hP,hstep,?_,?_⟩
  · intro x hgood
    let y := blockStart q H x
    have cy : clean y := ⟨pos_at_start hq _,hgood⟩
    obtain ⟨hz,he⟩ := chosen y cy
    have hx := in_start_block hq hH x
    obtain ⟨j,eq,hj⟩ := between_blocks (x := x) (z := t y) hq 0 hx (by simpa using hz)
    have osc := localOsc (t y) j (hj.trans (by push_cast; linarith))
    rw [← eq] at osc
    have hv' := (constant_on_block v hq V J hc hJ cy.1 cy.2 hx).trans (constant_on_block v hq V J hc hJ cy.1 cy.2 hz).symm
    rw [hval,backAnchor_at_good V _ hgood,gv y cy,hv']
    obtain ⟨l₁,u₁⟩ := abs_le.mp he; obtain ⟨l₂,u₂⟩ := abs_le.mp osc
    rw [abs_le]; constructor <;> linarith
  · intro x
    let y := blockStart q H x
    let n := backwardLength V y s hs
    let z := backAnchor V y s hs
    have cy : blockPos q H y = 0 := pos_at_start hq _
    have cz : clean z := ⟨start_translate_blocks hq cy n,backAnchor_good V y s hs⟩
    have hn : n ≤ V.card := backwardLength_bound V y s hs
    rw [hval]; exact smooth (Nat.le_succ_of_le hn) cz (in_start_block hq hH x)

end Littlewood
