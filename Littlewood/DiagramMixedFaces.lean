module

public import Littlewood.DiagramFaceFloors
public import Littlewood.ChordMaximum
public import Littlewood.DiagramLowMahler
public import Littlewood.DiagramBandQuadrature

@[expose] public section

/-! Two direct face configurations in Lemmas 4.14 and 4.15. -/
noncomputable section
open Real MeasureTheory Polynomial Finset Filter
open scoped Classical
namespace Littlewood.Diagrams

private theorem SignedFace.zero_mem (P : SignedFace) : 0 ∈ P.poly.support := by
  rw [Polynomial.mem_support_iff]; rcases P.constant_unit with h|h <;> simp [h]

theorem SignedFace.one_term_norm (P : SignedFace) (card : P.poly.support.card=1) (v : Torus) :
    ‖P.value v‖=1 := by
  obtain ⟨k,hk⟩ := card_eq_one.mp card
  have z := P.zero_mem; rw [hk,mem_singleton] at z; subst k
  have eq := P.poly.as_sum_support_C_mul_X_pow
  rw [hk,sum_singleton,pow_zero,mul_one] at eq
  unfold SignedFace.value; nth_rw 1 [eq]
  rcases P.constant_unit with h|h <;> simp [h]

/-- The sign of the second coefficient decides between a chord and its half-period translate. -/
theorem SignedFace.two_term_norm (P : SignedFace) (card : P.poly.support.card=2) :
    ∃ d : ℕ, 0<d ∧ d=P.poly.natDegree ∧ ∃ plus : Bool, ∀ v : Torus,
      ‖P.value v‖=‖1+(if plus then 1 else -1 : ℂ)*fourier (d:ℤ) v‖ := by
  have size : (P.poly.support.erase 0).card=1 := by rw [card_erase_of_mem P.zero_mem,card]
  obtain ⟨d,hd⟩ := card_eq_one.mp size
  have de : d ∈ P.poly.support.erase 0 := hd ▸ mem_singleton_self _
  obtain ⟨nz,mem⟩ := mem_erase.mp de
  have supp : P.poly.support={0,d} := by rw [← hd,insert_erase P.zero_mem]
  have eq := P.poly.as_sum_support_C_mul_X_pow
  rw [supp,sum_insert (by simpa using nz.symm),sum_singleton,pow_zero,mul_one] at eq
  have pNZ : P.poly ≠ 0 := by intro e; simpa [e] using P.zero_mem
  have deg : d=P.poly.natDegree := by
    apply le_antisymm (le_natDegree_of_mem_supp _ mem)
    have top := natDegree_mem_support_of_nonzero pNZ
    rw [supp,mem_insert,mem_singleton] at top; omega
  have value (v : Torus) : P.value v=(P.poly.coeff 0:ℂ)+(P.poly.coeff d:ℂ)*fourier (d:ℤ) v := by
    unfold SignedFace.value; nth_rw 1 [eq]; rw [character_nat]; simp
  refine ⟨d,Nat.pos_of_ne_zero nz,deg,?_⟩
  rcases P.constant_unit with a|a <;> rcases P.units d mem with b|b
  · exact ⟨true,fun v => by rw [value,a,b]; simp⟩
  · exact ⟨false,fun v => by rw [value,a,b]; simp⟩
  · exact ⟨false,fun v => by rw [value,a,b]; push_cast; simp only [if_false,one_mul,neg_one_mul]; rw [← norm_neg]; congr 1; ring⟩
  · exact ⟨true,fun v => by rw [value,a,b]; push_cast; simp only [if_true,one_mul,neg_one_mul]; rw [← norm_neg]; congr 1; ring⟩

private theorem chord_rotation {d : ℕ} (hd : 0<d) (plus : Bool) :
    ∃ τ : Torus → Torus, MeasurePreserving τ torusHaar torusHaar ∧ ∀ v : Torus,
      ‖1+(if plus then 1 else -1 : ℂ)*fourier (d:ℤ) v‖=‖1-fourier 1 (τ v)‖ := by
  have mp := Measure.measurePreserving_zsmul torusHaar (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne')
  have ch (v : Torus) : fourier 1 ((d:ℤ) • v)=fourier (d:ℤ) v := by simp only [fourier_apply,one_zsmul]
  cases plus
  · exact ⟨_,mp,fun v => by rw [ch]; simp [sub_eq_add_neg]⟩
  · let half : Torus := ((1/2:ℝ):Torus)
    have shift (x : Torus) : fourier 1 (x+half)= -fourier 1 x :=
      shift_character (fun _ => x)
    refine ⟨(fun v => (d:ℤ) • v+half),(measurePreserving_add_right torusHaar half).comp mp,?_⟩
    intro v; rw [shift,ch]; simp

/-- The two moduli are a chord and either the same chord or one, in either order. -/
def ChordFaces (P Q : SignedFace) (equal : Bool) : Prop :=
  ∃ τ : Torus → Torus, MeasurePreserving τ torusHaar torusHaar ∧ ∀ v,
    let a := ‖1-fourier 1 (τ v)‖
    let b := if equal then a else 1
    (‖P.value v‖=a ∧ ‖Q.value v‖=b) ∨ (‖Q.value v‖=a ∧ ‖P.value v‖=b)

theorem chordFaces_mixed {P Q : SignedFace} (one : P.poly.support.card=1) (two : Q.poly.support.card=2) :
    ChordFaces P Q false := by
  obtain ⟨d,hd,_,b,ch⟩ := Q.two_term_norm two
  obtain ⟨τ,mp,shift⟩ := chord_rotation hd b
  exact ⟨τ,mp,fun v => Or.inr ⟨(ch v).trans (shift v),P.one_term_norm one v⟩⟩

theorem chordFaces_equal {P Q : SignedFace} (two : Q.poly.support.card=2)
    (same : ∀ v, ‖P.value v‖=‖Q.value v‖) : ChordFaces P Q true := by
  obtain ⟨d,hd,_,b,ch⟩ := Q.two_term_norm two
  obtain ⟨τ,mp,shift⟩ := chord_rotation hd b
  exact ⟨τ,mp,fun v => Or.inr ⟨(ch v).trans (shift v),(same v).trans ((ch v).trans (shift v))⟩⟩

theorem FaceComparison.chord_one_mahler {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    (law : ChordFaces P Q false) : 1.8 ≤ G.sqMahler := by
  obtain ⟨τ,mp,ord⟩ := law
  let f (v : Torus) := max ‖1-fourier 1 v‖ 1
  have fp (v : Torus) : 0<f v := zero_lt_one.trans_le (le_max_right ..)
  have fc : Continuous f := by dsimp [f]; fun_prop
  have li := (fc.log fun v => (fp v).ne').integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  have lτ := (mp.integrable_comp li.aestronglyMeasurable).mpr li
  have good : finiteLog torusHaar (fun v => (f (τ v))^2) := ⟨.of_forall fun v => sq_pos_of_pos (fp _),
    by simpa only [log_pow,Nat.cast_ofNat,Function.comp_apply] using lτ.const_mul 2⟩
  have swap (v) : max ‖P.value v‖ ‖Q.value v‖=f (τ v) := by
    rcases ord v with ⟨p,q⟩|⟨q,p⟩
    · rw [p,q]; rfl
    · rw [p,q,max_comm]; rfl
  have floor := comp.mahler_floor
  simp_rw [swap] at floor
  rw [geometricMean,if_pos good] at floor
  simp only [log_pow,Nat.cast_ofNat,integral_const_mul] at floor
  rw [integral_pullback (g := fun v => log (f v)) mp li.aestronglyMeasurable] at floor
  apply le_trans _ floor; apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<1.8)).mp
  have h := log_le_log (show 0<(1.8:ℝ)^3 by norm_num) (show (1.8:ℝ)^3 ≤ 6 by norm_num)
  rw [log_pow] at h
  have l : log 6/6 ≤ ∫ v,log (f v) ∂torusHaar := chord_log_max_one
  norm_num only [Nat.cast_ofNat] at h; linarith only [h,l]

/-- One monomial face and one binomial face force the large-Mahler
alternative, for any distance between the two terms. -/
theorem FaceComparison.mixed_mahler {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    (one : P.poly.support.card=1) (two : Q.poly.support.card=2) : 1.8 ≤ G.sqMahler :=
  comp.chord_one_mahler (chordFaces_mixed one two)

theorem FaceComparison.mixed_low {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    (one : P.poly.support.card=1) (two : Q.poly.support.card=2) :
    1/14+0.0075 < G.low := G.low_of_large_mahler (comp.mixed_mahler one two)

/-- Complementary chords have constant squared sum, equal to four. -/
theorem complementary_chord_squares (z : ℂ) (hz : ‖z‖=1) : ‖1-z‖^2+‖1+z‖^2=4 := by
  have e := parallelogram_law_with_norm_mul ℝ (1:ℂ) z
  rw [norm_one,hz] at e; nlinarith only [e]

private theorem twoTerm_spread {a b T U k c : ℝ} (spread : 4 ≤ a^2+b^2) (ht : 0<T) (tu : T ≤ U)
    (kk : 1 ≤ k^2) (disc : (k^2-1)*U ≤ 8) (slope : 0 ≤ 2*c-1-k) (reach : (2*c-1-k)*U ≤ 4) :
    c*T ≤ twoTerm T a b := by
  have l := (mul_le_mul_of_nonneg_left tu (sub_nonneg.mpr kk)).trans disc
  have dl : (k*T)^2 ≤ T^2+8*T := by nlinarith only [mul_le_mul_of_nonneg_right l ht.le]
  have norm : T^2+8*T ≤ (T+a^2+b^2)^2-4*(a*b)^2 := by
    nlinarith only [sq_nonneg (a^2-b^2),mul_le_mul_of_nonneg_left spread (show 0 ≤ 2*T by positivity)]
  have root := le_sqrt_of_sq_le (dl.trans norm)
  have near := (mul_le_mul_of_nonneg_left tu slope).trans reach
  rw [twoTerm_root,Quadrature.largeRoot]; linarith only [root,spread,near]

/-- A lower bound by a two-term mean with squared amplitudes summing
to at least four suffices for the strong band threshold. -/
theorem Diagram.band_of_spread_signal (G : Diagram) {f g : Torus → ℝ} (fc : Continuous f) (gc : Continuous g)
    (spread : ∀ v, 4 ≤ (f v)^2+(g v)^2)
    (floor : ∀ {T : ℝ},0<T → geometricMean torusHaar (fun v => twoTerm T (f v) (g v)) ≤ G.regularizedMahler T) :
    2.408 < exp G.band := by
  have atTime (i : Bool) (c k : ℝ) (hc : 0<c) (kk : 1 ≤ k^2) (disc : (k^2-1)*(if i then 3.042 else 1.542) ≤ 8)
      (slope : 0 ≤ 2*c-1-k) (reach : (2*c-1-k)*(if i then 3.042 else 1.542) ≤ 4) :
      c ≤ exp (G.logLayer (Quadrature.time i)) := by
    have tp : 0<Quadrature.time i := by cases i <;> dsimp [Quadrature.time] <;> positivity
    have ct : Continuous (fun v => twoTerm ((Quadrature.time i)^2) (f v) (g v)) := by dsimp [twoTerm]; fun_prop
    have b := (le_circle_mean ct (mul_pos hc (sq_pos_of_pos tp))
      (fun v => twoTerm_spread (spread v) (sq_pos_of_pos tp) (Quadrature.time_sq_upper i) kk disc slope reach)).trans (floor (sq_pos_of_pos tp))
    rw [G.regularizedMahler_sq tp,mul_comm c] at b
    exact le_of_mul_le_mul_left b (sq_pos_of_pos tp)
  have a := atTime false 2.9 2.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := atTime true 2.05 1.85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have margin : (2.408:ℝ) < sqrt (2.9*2.05) := lt_sqrt_of_sq_lt (by norm_num)
  exact (margin.trans_le (sqrt_le_sqrt (mul_le_mul a b (by norm_num) (exp_pos _).le))).trans_le G.band_two_scales

/-- A pointwise sum of squared face moduli at least four is enough for
both wide-diagram estimates. This includes the complementary-chord case. -/
theorem FaceComparison.spread_bounds {G H : Diagram} {P Q : SignedFace} (comp : FaceComparison G H P Q)
    (spread : ∀ v, 4 ≤ ‖P.value v‖^2+‖Q.value v‖^2) :
    2 ≤ G.sqMahler ∧ 2.408 < exp G.band := by
  have cf : Continuous (fun v => (max ‖P.value v‖ ‖Q.value v‖)^2) := by fun_prop
  have m : 2 ≤ G.sqMahler := by
    apply (le_circle_mean cf (by norm_num : (0:ℝ)<2) ?_).trans comp.mahler_floor
    intro v
    have l := pow_le_pow_left₀ (norm_nonneg (P.value v)) (le_max_left ‖P.value v‖ ‖Q.value v‖) 2
    have r := pow_le_pow_left₀ (norm_nonneg (Q.value v)) (le_max_right ‖P.value v‖ ‖Q.value v‖) 2
    linarith only [l,r,spread v]
  refine ⟨m,G.band_of_spread_signal P.value_continuous.norm Q.value_continuous.norm spread (fun ht => ?_)⟩
  exact (le_add_of_nonneg_right (circle_geometricMean_nonneg _)).trans (comp.positive_floor ht)

end Littlewood.Diagrams
