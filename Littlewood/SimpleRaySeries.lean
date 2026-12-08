module

public import Littlewood.InverseLayerIntegral
public import Littlewood.SimpleRayProjection

@[expose] public section

/-! The horizontal Fourier coefficients of a normalized simple-ray diagram.
The order of its rows is fixed before evaluating the vertical variable. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace Littlewood.Diagrams.SimpleRay

def radius (X : Finset (ℤ×ℤ)) : ℕ := X.sup (fun p => p.1.natAbs)+1
def block (X : Finset (ℤ×ℤ)) : Finset ℤ := (range (radius X)).image ((↑) : ℕ → ℤ)
def support (X : Finset (ℤ×ℤ)) := X.image Prod.fst ∪ block X

abbrev rowCount (X : Finset (ℤ×ℤ)) := (support X).card
def position (X : Finset (ℤ×ℤ)) (j : ℕ) : ℤ :=
  if h : j < rowCount X then ((support X).orderIsoOfFin rfl ⟨j,h⟩ : ℤ)
  else (radius X : ℤ)+((j-rowCount X:ℕ):ℤ)

private theorem pos_mem (X : Finset (ℤ×ℤ)) {j : ℕ} (hj : j < rowCount X) : position X j ∈ support X := by
  rw [position,dite_eq_left hj]; exact ((support X).orderIsoOfFin rfl ⟨j,hj⟩).property

private theorem bounds (X : Finset (ℤ×ℤ)) {k : ℤ} (hk : k ∈ support X) :
    -(radius X : ℤ) ≤ k ∧ k < radius X := by
  rcases mem_union.mp hk with a|b
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    have le := le_sup (s := X) (f := fun p : ℤ×ℤ => p.1.natAbs) hp
    have l := Int.le_natAbs (a := p.1); have r := Int.le_natAbs (a := -p.1)
    rw [Int.natAbs_neg] at r; unfold radius; omega
  · obtain ⟨n,hn,rfl⟩ := mem_image.mp b; have := mem_range.mp hn; omega

private theorem position_inc (X : Finset (ℤ×ℤ)) : StrictMono (position X) := by
  intro i j ij
  by_cases hj : j < rowCount X
  · have hi := ij.trans hj
    simp only [position,dite_eq_left hi,dite_eq_left hj]
    exact ((support X).orderIsoOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin (rowCount X)) < ⟨j,hj⟩ from ij)
  · by_cases hi : i < rowCount X
    · have lt := (bounds X (pos_mem X hi)).2
      have e : position X j=(radius X:ℤ)+((j-rowCount X:ℕ):ℤ) := by simp only [position,dite_eq_right hj]
      rw [e]; omega
    · simp only [position,dite_eq_right hi,dite_eq_right hj]; omega

private theorem position_lb (X : Finset (ℤ×ℤ)) (j : ℕ) : 0 ≤ position X j+(radius X : ℤ) := by
  by_cases h : j < rowCount X
  · have := (bounds X (pos_mem X h)).1; omega
  · rw [position,dite_eq_right h]; positivity

def fibre (X : Finset (ℤ×ℤ)) (k : ℤ) := (X.filter (fun p => p.1=k)).image Prod.snd

def row (X : Finset (ℤ×ℤ)) (k : ℤ) (v : Torus) :=
  (if 0 ≤ k then 1-fourier 1 v else 0)+rowSum (fibre X k) v

def coefficient (X : Finset (ℤ×ℤ)) (j : ℕ) := row X (position X j)

theorem coefficient_continuous (X : Finset (ℤ×ℤ)) (j : ℕ) : Continuous (coefficient X j) := by
  unfold coefficient row; split_ifs
  · exact ((continuous_const.sub (fourier 1).continuous).add (continuous_finsetSum _ fun m _ => (fourier m).continuous))
  · exact continuous_const.add (continuous_finsetSum _ fun m _ => (fourier m).continuous)

private theorem row_empty (X : Finset (ℤ×ℤ)) {k : ℤ} (h : (radius X : ℤ) ≤ k) : fibre X k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨p,hp,_⟩ := mem_image.mp hm
  obtain ⟨pX,pk⟩ := mem_filter.mp hp
  have lt := (bounds X (mem_union_left _ (mem_image.mpr ⟨p,pX,pk⟩))).2
  omega

def series (X : Finset (ℤ×ℤ)) (v : Torus) (hv : 1-fourier 1 v ≠ 0) : InverseLayer.Series where
  freq j := (position X j+(radius X : ℤ)).toNat
  coeff j := coefficient X j v
  increasing i j lt := by
    change (position X i+↑(radius X)).toNat < (position X j+↑(radius X)).toNat
    have e := position_inc X lt; have l := position_lb X i; omega
  cutoff := rowCount X
  residue := 1-fourier 1 v
  nonzero := hv
  tail j hj := by
    have h : ¬j < rowCount X := by omega
    have h' : ¬j+1 < rowCount X := by omega
    have le : (radius X : ℤ) ≤ position X j := by rw [position,dite_eq_right h]; omega
    constructor
    · simp only [coefficient,row,ite_eq_left ((Int.natCast_nonneg _).trans le),row_empty X le,rowSum,sum_empty,add_zero]
    · simp only [position,dite_eq_right h,dite_eq_right h']; omega

private theorem sum_positions (X : Finset (ℤ×ℤ)) (f : ℤ → ℂ) :
    ∑ j ∈ range (rowCount X), f (position X j)=∑ k ∈ support X,f k := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin (rowCount X), f ((support X).orderIsoOfFin rfl j) := by
      apply sum_congr rfl; intro j _; rw [position,dite_eq_left j.isLt]
    _ = ∑ k : support X,f k := ((support X).orderIsoOfFin rfl).toEquiv.sum_comp (fun k : support X => f k)
    _ = _ := Finset.sum_coe_sort ..

private theorem fibre_sum (X : Finset (ℤ×ℤ)) (z v : Torus) :
    ∑ k ∈ support X,rowSum (fibre X k) v*fourier k z=extraSum X z v := by
  have maps (p : ℤ×ℤ) (hp : p∈X) : p.1 ∈ support X := mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)
  rw [extraSum,← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl; intro k _
  unfold rowSum fibre; rw [sum_image,sum_mul]; swap
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  apply sum_congr rfl; intro p hp; rw [← (mem_filter.mp hp).2,mul_comm]

private theorem row_polynomial (X : Finset (ℤ×ℤ)) (z v : Torus) :
    ∑ j ∈ range (rowCount X),coefficient X j v*fourier (position X j) z=
      (1-fourier 1 v)*(∑ n ∈ range (radius X),fourier (n:ℤ) z)+extraSum X z v := by
  change ∑ j ∈ range (rowCount X),(fun k => row X k v*fourier k z) (position X j)=_
  rw [sum_positions X (fun k => row X k v*fourier k z)]; simp only [row,add_mul,sum_add_distrib,fibre_sum]; congr 1
  have e : (support X).filter (fun k : ℤ => 0 ≤ k)=block X := by
    ext k; rw [mem_filter]; constructor
    · rintro ⟨m,kn⟩; exact mem_image.mpr ⟨k.toNat,mem_range.mpr (by have := (bounds X m).2; omega),Int.toNat_of_nonneg kn⟩
    · intro m; obtain ⟨n,hn,rfl⟩ := mem_image.mp m; exact ⟨mem_union_right _ m,by positivity⟩
  simp_rw [ite_mul,zero_mul]; rw [← sum_filter,e,block,sum_image (by intro i _ j _ e; exact Int.ofNat.inj e),mul_sum]

/-- The pole and the normalized diagram agree in modulus after the common
frequency shift. -/
theorem series_norm (X : Finset (ℤ×ℤ)) (z v : Torus) (hz : 1-fourier 1 z ≠ 0) (hv : 1-fourier 1 v ≠ 0) :
    ‖(series X v hv).value z‖=‖model z v+extraSum X z v‖ := by
  let R := series X v hv
  have freq (j) : (R.freq j:ℤ)=position X j+↑(radius X) := Int.toNat_of_nonneg (position_lb X j)
  have last : position X (rowCount X)=(radius X:ℤ) := by simp [position]
  have e (j : ℕ) : R.coeff j*fourier (R.freq j:ℤ) z=fourier (radius X:ℤ) z*(coefficient X j v*fourier (position X j) z) := by
    rw [freq,fourier_add]; change coefficient X j v*_= _; ring
  have geom := geom_sum_mul (fourier 1 z) (radius X)
  simp_rw [← character_nat _ z] at geom
  have eq : R.value z=fourier (radius X:ℤ) z*(model z v+extraSum X z v) := by
    dsimp only [InverseLayer.Series.value,InverseLayer.Series.numerator]
    change ((1-fourier 1 z)*(∑ j ∈ range (rowCount X),R.coeff j*fourier (R.freq j:ℤ) z)+
      (1-fourier 1 v)*fourier (R.freq (rowCount X):ℤ) z)/(1-fourier 1 z)=_
    simp_rw [e]; rw [← mul_sum,row_polynomial,freq,last,fourier_add,model]
    field_simp [hz]; rw [show fourier (radius X:ℤ) z=1+(∑ n ∈ range (radius X),fourier (n:ℤ) z)*(fourier 1 z-1) by linear_combination -geom]; ring
  change ‖R.value z‖=_; rw [eq,norm_mul,norm_character,one_mul]

theorem coefficient_gains (X : Finset (ℤ×ℤ)) (off : ∀ p ∈ X,p.2 ≠ 0 ∧ p.2 ≠ 1)
    {j : ℕ} (hj : j < rowCount X) :
    (if position X j < 0 then 2-6/π else 0) ≤
      ∫ v : Torus,rowWeight v*(‖coefficient X j v‖-chord v) ∂torusHaar := by
  let k := position X j
  by_cases neg : k < 0
  · have pure : (fibre X k).Nonempty := by
      rcases mem_union.mp (pos_mem X hj) with m|m
      · obtain ⟨p,hp,pk⟩ := mem_image.mp m
        exact ⟨p.2,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,pk⟩,rfl⟩⟩
      · obtain ⟨n,_,e⟩ := mem_image.mp m; change (n:ℤ)=k at e; omega
    simpa only [coefficient,row,← show k=position X j from rfl,ite_eq_left neg,ite_eq_right (not_le.mpr neg),zero_add] using pure_row_gain (fibre X k) pure
  · have good (m : ℤ) (hm : m ∈ fibre X k) : m ≠ 0 ∧ m ≠ 1 := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm; exact off p (mem_filter.mp hp).1
    simpa only [coefficient,row,← show k=position X j from rfl,ite_eq_right neg,ite_eq_left (le_of_not_gt neg),mixedRow] using mixed_row_gain (fibre X k) good

theorem leading_negative (X : Finset (ℤ×ℤ)) {p : ℤ×ℤ} (hp : p ∈ X) (pn : p.1 < 0) :
    0 < rowCount X ∧ position X 0 < 0 := by
  have m : p.1 ∈ support X := mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)
  have c : 0 < rowCount X := card_pos.mpr ⟨_,m⟩
  refine ⟨c,lt_of_le_of_lt ?_ pn⟩
  rw [position,dite_eq_left c]; change (support X).orderEmbOfFin rfl ⟨0,c⟩ ≤ p.1
  rw [orderEmbOfFin_zero (s := support X) rfl c]; exact min'_le _ _ m

end Littlewood.Diagrams.SimpleRay
