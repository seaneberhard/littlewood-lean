module

public import Littlewood.InverseLayerCoefficients
public import Littlewood.InverseLayerRay

@[expose] public section

/-! The inverse-layer coefficient estimate for a rational series. Approximate
outer multipliers give the sharp constant without a separate Fejér–Riesz theorem. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Littlewood.InverseLayer.Series

def mass (R : Series) (p : ℝ) :=
  prefixMass R.coeff p R.cutoff+(‖R.residue‖*p^R.cutoff)/(1-p)

theorem mass_pos (R : Series) {p : ℝ} (hp : 0<p) (pl : p<1) : 0<R.mass p :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
    (div_pos (mul_pos (norm_pos_iff.mpr R.nonzero) (pow_pos hp _)) (sub_pos.mpr pl))

theorem prefix_tendsto (R : Series) {p : ℝ} (hp : 0<p) (pl : p<1) :
    Tendsto (fun k => prefixMass R.coeff p (R.cutoff+k)) atTop (𝓝 (R.mass p)) := by
  have split (N : ℕ) : prefixMass R.coeff p (R.cutoff+N)=prefixMass R.coeff p R.cutoff+
      (‖R.residue‖*p^R.cutoff)*(∑ k ∈ range N,p^k) := by
    dsimp only [prefixMass]; rw [sum_range_add,mul_sum]; congr 1
    apply sum_congr rfl; intro k _; rw [(R.tail (R.cutoff+k) (Nat.le_add_right ..)).1,pow_add]; ring
  simp_rw [split]
  unfold mass; rw [div_eq_mul_inv]
  exact tendsto_const_nhds.add ((hasSum_geometric_of_lt_one hp.le pl).tendsto_sum_nat.const_mul _)

private theorem finite_bessel {f : Torus → ℂ} (fc : Continuous f) (S : Finset ℕ) :
    ∑ k ∈ S,‖fourierCoeff f (k:ℤ)‖^2 ≤ ∫ z,‖f z‖^2 ∂torusHaar := by
  have h := bessel_finite (S.image (fun k : ℕ => (k:ℤ))) (fc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rwa [sum_image (by intro i _ j _ e; exact Int.ofNat.inj e)] at h

private theorem coefficient_bound (R : Series) (h : C(Torus,ℂ)) (analytic : ∀ k : ℤ,k<0 → fourierCoeff h k=0)
    {p t : ℝ} (hp : 0<p) (pl : p<1) (tp : 0<t) (w : ∀ z,R.weight t z*‖h z‖^2 ≤ 1) :
    (t^2+(R.mass p)^2)*‖fourierCoeff h 0‖^2 ≤ t^2+(p*R.mass p)^2 := by
  let U (z : Torus) := (1-fourier 1 z)*h z
  let F (z : Torus) := R.numerator R.cutoff z*h z
  let q (k : ℕ) := fourierCoeff U (k:ℤ)
  let v (k : ℕ) := fourierCoeff F (k:ℤ)
  let Q := (∫ z,‖U z‖^2 ∂torusHaar)-‖q 0‖^2
  let V := ∫ z,‖F z‖^2 ∂torusHaar
  have uc : Continuous U := (continuous_const.sub (fourier 1).continuous).mul h.continuous
  have fc : Continuous F := (R.numerator_continuous _).mul h.continuous
  have ci {E : Type} [NormedAddCommGroup E] {f : Torus → E} (c : Continuous f) :
      Integrable f torusHaar := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have shift (k : ℤ) : fourierCoeff U k=fourierCoeff h k-fourierCoeff h (k-1) := by
    have eq : U=(fun z => h z-fourier 1 z*h z) := by funext z; dsimp [U]; ring
    rw [eq,coeff_sub (f := (⇑h)) (g := fun z => fourier 1 z*h z) (ci h.continuous) (ci ((fourier 1).continuous.mul h.continuous)),coeff_modulate]
  have neg (k : ℤ) (hk : k<0) : fourierCoeff U k=0 := by rw [shift,analytic k hk,analytic _ (by omega),sub_self]
  have zero : q 0=fourierCoeff h 0 := by
    change fourierCoeff U (0:ℤ)=fourierCoeff h 0
    rw [shift,analytic ((0:ℤ)-1) (by decide),sub_zero]
  have input (S : Finset ℕ) (hs : 0 ∉ S) : ∑ k ∈ S,‖q k‖^2 ≤ Q := by
    have hb := finite_bessel uc (insert 0 S); rw [sum_insert hs] at hb
    change ‖q 0‖^2+_ ≤ _ at hb; dsimp only [Q]; exact le_sub_iff_add_le.mpr ((add_comm ..).le.trans hb)
  have budget : ‖q 0‖^2+Q+V/t^2 ≤ 1 := by
    let g (z : Torus) := ‖U z‖^2+‖F z‖^2/t^2
    have point (z : Torus) : g z ≤ 1 := by
      have eq : g z=R.weight t z*‖h z‖^2 := by dsimp [g,U,F,weight]; rw [norm_mul,norm_mul]; ring
      exact eq.le.trans (w z)
    have cmp := integral_mono (ci ((uc.norm.pow 2).add ((fc.norm.pow 2).div_const (t^2)))) (integrable_const (1:ℝ)) point
    change (∫ z,‖U z‖^2+‖F z‖^2/t^2 ∂torusHaar) ≤ _ at cmp
    rw [integral_add (f := fun z => ‖U z‖^2) (g := fun z => ‖F z‖^2/t^2) (ci (uc.norm.pow 2))
      (ci ((fc.norm.pow 2).div_const _)),integral_div,integral_const,probReal_univ,one_smul] at cmp
    dsimp only [Q,V]; linarith only [cmp]
  have prefixes (K : ℕ) :
      (t^2+(prefixMass R.coeff p (R.cutoff+K))^2)*‖q 0‖^2 ≤ t^2+(p*prefixMass R.coeff p (R.cutoff+K))^2 := by
    let N := R.cutoff+K
    apply prefix_bound N R.coeff q v R.freq hp pl tp R.increasing _ input (finite_bessel fc) budget
    intro i hi
    let term (j : ℕ) (z : Torus) := R.coeff j*(fourier (R.freq j:ℤ) z*U z)
    let last (z : Torus) := R.residue*(fourier (R.freq N:ℤ) z*h z)
    have eq : F=(∑ j ∈ range N,term j)+last := by
      funext z; dsimp only [F]; rw [← R.numerator_stable (N := N) (Nat.le_add_right ..) z]
      simp only [numerator,Pi.add_apply,Finset.sum_apply,last,term,U,add_mul,mul_sum,sum_mul]
      congr 1
      · apply sum_congr rfl; intro j _; ring
      · ring
    have tc (j) : Continuous (term j) := continuous_const.mul ((fourier _).continuous.mul uc)
    have lc : Continuous last := continuous_const.mul ((fourier _).continuous.mul h.continuous)
    have sumI : Integrable (∑ j ∈ range N,term j) torusHaar := integrable_finsetSum' _ fun j _ => ci (tc j)
    have fn : (R.freq i:ℤ)-(R.freq N:ℤ)<0 := sub_neg.mpr (by exact_mod_cast R.increasing hi)
    dsimp only [v]; rw [eq,fourierCoeff.add sumI (ci lc),Pi.add_apply,fourierCoeff.sum _ _ (fun j _ => ci (tc j)),Finset.sum_apply]
    simp only [last,term,fourierCoeff.const_mul,coeff_modulate,analytic _ fn,mul_zero,add_zero]
    calc
      _ = ∑ j ∈ range (i+1),R.coeff j*fourierCoeff U ((R.freq i:ℤ)-(R.freq j:ℤ)) := by
        apply Eq.symm; apply sum_subset (range_subset_range.mpr hi)
        intro j _ hj
        have ij : i<j := by simp only [mem_range] at hj; omega
        rw [neg _ (sub_neg.mpr (by exact_mod_cast R.increasing ij)),mul_zero]
      _ = _ := by
        apply sum_congr rfl; intro j hj
        have le : j ≤ i := by have := mem_range.mp hj; omega
        dsimp only [q]; rw [Nat.cast_sub (R.increasing.monotone le)]
  rw [← zero]
  have lim := R.prefix_tendsto hp pl
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add (lim.pow 2)).mul_const _) (tendsto_const_nhds.add ((lim.const_mul p).pow 2)) prefixes

/-- The sharp estimate before inversion, at arbitrary positive height t. -/
theorem coefficient_layer (R : Series) {p t : ℝ} (hp : 0<p) (pl : p<1) (tp : 0<t) :
    (t^2+(R.mass p)^2)*exp (-R.layer t) ≤ t^2+(p*R.mass p)^2 := by
  have approx (ε : ℝ) (ep : 0<ε) :
      (t^2+(R.mass p)^2)*exp (-R.layer t-2*ε) ≤ t^2+(p*R.mass p)^2 := by
    obtain ⟨h,neg,budget,center⟩ := outer_minorant (R.weight t) (R.weight_continuous t) (R.weight_pos tp) ep
    rw [← (R.layer_formula tp).2] at center
    have cs := pow_le_pow_left₀ (exp_pos _).le center 2
    have ex : exp (-R.layer t-2*ε)=(exp (-R.layer t/2-ε))^2 := by rw [pow_two,← exp_add]; congr 1; ring
    rw [ex]; exact (mul_le_mul_of_nonneg_left cs (by positivity)).trans (coefficient_bound R h neg hp pl tp budget)
  have lim : Tendsto (fun ε : ℝ => (t^2+(R.mass p)^2)*exp (-R.layer t-2*ε)) (𝓝[>] 0)
      (𝓝 ((t^2+(R.mass p)^2)*exp (-R.layer t))) := by
    have c : Continuous (fun ε : ℝ => (t^2+(R.mass p)^2)*exp (-R.layer t-2*ε)) := by fun_prop
    have h := (c.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [mul_zero,sub_zero] using h
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with ε ep using approx ε ep

/-- The superlevel-set form of Lemma 2.34(ii). -/
theorem layer_lower (R : Series) {p t : ℝ} (hp : 0<p) (pl : p<1) (tp : 0<t) (height : t ≤ √p*R.mass p) :
    -log p ≤ R.layer t := by
  have h := R.coefficient_layer hp pl tp
  have sq := pow_le_pow_left₀ tp.le height 2; rw [mul_pow,sq_sqrt hp.le] at sq
  have hh : t^2+(p*R.mass p)^2 ≤ (t^2+(R.mass p)^2)*p := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr pl.le)]
  have bound := (le_of_mul_le_mul_left (h.trans hh) (by positivity))
  have lg := log_le_log (exp_pos _) bound
  rw [log_exp] at lg; linarith only [lg]

end Littlewood.InverseLayer.Series
