module

public import Littlewood.DirichletAsymptotic
public import Littlewood.ClusterWaves

@[expose] public section

/-! Proposition 2.29. Rescaling the two kernels gives them the same
numerator. The relative denominator error is O(|M−N|/M) on the shared arc. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Littlewood

private theorem chord_wave (x : ℝ) : unitChord (x:Torus)=‖wave x-1‖ := by
  change ‖1-fourier (-1) (x:Torus)‖=‖fourier 1 (x:Torus)-1‖
  rw [fourier_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,norm_sub_rev,map_one]

private theorem chord_linear {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) : 4*x ≤ unitChord (x:Torus) := by
  have h := (fourier_chord_bounds (x:Torus)).1
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr (by simpa [abs_of_nonneg hx] using hhalf),
    abs_of_nonneg hx] at h
  exact h

private def den (N : ℕ) (s : ℝ) := N*unitChord ((s/N:ℝ):Torus)

private theorem scaled_den {N : ℕ} (hn : 0 < N) (s : ℝ) :
    scaledMass N s * den N s = unitChord (s:Torus) := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := dirichletMass_chord N ((s/N:ℝ):Torus)
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (N:ℝ)*(s/N)=s by field_simp] at h
  change (dirichletMass N _/N)*((N:ℝ)*_)=_
  rw [← mul_assoc,div_mul_cancel₀ _ hp]; exact h

private theorem den_lower {N : ℕ} {s : ℝ} (hn : 0 < N) (hs : 0 ≤ s) (hhalf : s ≤ N/2) :
    4*s ≤ den N s := by
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  have h := chord_linear (div_nonneg hs hp.le) ((div_le_iff₀ hp).mpr (by linarith only [hhalf]))
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  exact (by field_simp : 4*s=(N:ℝ)*(4*(s/N))).le

private theorem den_drift {N M : ℕ} (hn : 0<N) (hnm : N ≤ M) {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ N/2) :
    |den M s-den N s| ≤ (3*((M:ℝ)-N)/M)*den M s := by
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have nm : (N:ℝ) ≤ M := by exact_mod_cast hnm
  have m := n.trans_le nm
  let c (i : ℕ) := unitChord ((s/i:ℝ):Torus)
  have hc (i : ℕ) : 0 ≤ c i := norm_nonneg _
  have hsd := div_le_div_of_nonneg_left hs n nm
  have dist : |c M-c N| ≤ 2*π*(s/N-s/M) := by
    simp only [c,chord_wave]
    have h := abs_norm_sub_norm_le (wave (s/M)-1) (wave (s/N)-1)
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans ((wave_chord_le ..).trans_eq (by rw [abs_of_nonpos (sub_nonpos.mpr hsd)]; ring))
  have lin := den_lower (hn.trans_le hnm) hs (hhalf.trans (by linarith only [nm]))
  have mul : (N:ℝ)*(s/N-s/M)=((M:ℝ)-N)*(s/M) := by field_simp
  have scl : 4*(s/M) ≤ c M := (div_le_div_of_nonneg_right lin m.le).trans_eq (by dsimp only [den,c]; field_simp)
    |> le_trans (by rw [mul_div_assoc])
  have hh : (N:ℝ)*|c M-c N| ≤ ((M:ℝ)-N)*(2*c M) := by
    apply (mul_le_mul_of_nonneg_left dist n.le).trans
    rw [show (N:ℝ)*(2*π*(s/N-s/M))=2*π*((N:ℝ)*(s/N-s/M)) by ring,mul]
    apply (by ring : 2*π*(((M:ℝ)-N)*(s/M))=((M:ℝ)-N)*(2*π*(s/M))).le.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr nm)
    linarith only [scl,mul_le_mul_of_nonneg_right pi_lt_four.le (div_nonneg hs m.le)]
  change |(M:ℝ)*c M-(N:ℝ)*c N| ≤ (3*((M:ℝ)-N)/M)*((M:ℝ)*c M)
  rw [show (M:ℝ)*c M-(N:ℝ)*c N=((M:ℝ)-N)*c M+N*(c M-c N) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr nm),abs_of_nonneg (hc M),abs_of_pos n,
    ← mul_assoc,div_mul_cancel₀ _ m.ne']
  linarith only [hh]

private theorem scaled_drift {N M : ℕ} (hn : 0<N) (hnm : N ≤ M) {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ N/2) :
    |scaledMass M s-scaledMass N s| ≤ (3*((M:ℝ)-N)/M)*scaledMass N s := by
  have hm := hn.trans_le hnm
  have nm : (N:ℝ) ≤ M := by exact_mod_cast hnm
  have m : (0:ℝ)<M := by exact_mod_cast hm
  have n : (0:ℝ)<N := by exact_mod_cast hn
  rcases hs.eq_or_lt with rfl|hpos
  · have one (j : ℕ) (hj : (0:ℝ)<j) : scaledMass j 0=1 := by
      simp [scaledMass,dirichletMass,fourier_eval_zero,AddCircle.coe_zero,hj.ne']
    rw [one N n,one M m,sub_self,abs_zero,mul_one]; exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr nm)) m.le
  have hp := (mul_pos (by norm_num : (0:ℝ)<4) hpos).trans_le (den_lower hm hs (hhalf.trans (by linarith only [nm])))
  have h : (scaledMass M s-scaledMass N s)*den M s=scaledMass N s*(den N s-den M s) := by
    rw [sub_mul,mul_sub,scaled_den hn,scaled_den hm]
  have ha := congrArg abs h
  have nn : 0 ≤ scaledMass N s := div_nonneg (norm_nonneg _) n.le
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg nn,abs_sub_comm (den N s)] at ha
  apply le_of_mul_le_mul_right (a := den M s) _ hp
  rw [ha]
  exact (mul_le_mul_of_nonneg_left (den_drift hn hnm hs hhalf) nn).trans_eq (by ring)

/-- A uniform quantitative estimate for two positive lengths, with M ≥ N. -/
theorem dirichlet_length_difference {N M : ℕ} (hn : 0 < N) (hnm : N ≤ M) :
    |fourierL1 (interval M)-fourierL1 (interval N)| ≤
      3*((M:ℝ)-N)/M*fourierL1 (interval N)+((M:ℝ)-N)/N := by
  let a := (N:ℝ)/2
  let b := (M:ℝ)/2
  let c := 3*((M:ℝ)-N)/M
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have nm : (N:ℝ) ≤ M := by exact_mod_cast hnm
  have hm := hn.trans_le hnm
  have h0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have mass (L : ℕ) : fourierL1 (interval L)=2*∫ s in (0:ℝ)..(L:ℝ)/2,scaledMass L s :=
    mass_half ⟨0,1,by decide,L⟩
  let I := ∫ s in (0:ℝ)..a,scaledMass M s-scaledMass N s
  let E := ∫ s in a..b,scaledMass M s
  have cI : |I| ≤ c*(∫ s in (0:ℝ)..a,scaledMass N s) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) h0 (((scaled_cont M).sub (scaled_cont N)).abs.intervalIntegrable ..)
      ((continuous_const.mul (scaled_cont N)).intervalIntegrable ..) (fun s (hs : s ∈ Icc 0 a) => scaled_drift hn hnm hs.1 hs.2)
    change (∫ s in (0:ℝ)..a,|scaledMass M s-scaledMass N s|) ≤ ∫ s in (0:ℝ)..a,c*scaledMass N s at h
    rw [intervalIntegral.integral_const_mul] at h
    exact (intervalIntegral.abs_integral_le_integral_abs h0).trans h
  have tail (s : ℝ) (hs : s ∈ Icc a b) : scaledMass M s ≤ 1/N := by
    have hp := den_lower hm (h0.trans hs.1) hs.2
    have nc : (N:ℝ)*2 ≤ den M s := (by dsimp [a] at hs; linarith only [hs.1] : (N:ℝ)*2 ≤ 4*s).trans hp
    have nn : 0 ≤ scaledMass M s := div_nonneg (norm_nonneg _) (Nat.cast_nonneg M)
    have cap : unitChord (s:Torus) ≤ 2 := by simpa only [unitChord,norm_one,norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (fourier (-1) (s:Torus))
    have h := (mul_le_mul_of_nonneg_left nc nn).trans ((scaled_den hm s).le.trans cap)
    apply (le_div_iff₀ n).mpr; linarith only [h]
  have e₀ : 0 ≤ E := intervalIntegral.integral_nonneg hab (fun s _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg M))
  have e₁ := intervalIntegral.integral_mono_on (μ := volume) hab ((scaled_cont M).intervalIntegrable ..) intervalIntegrable_const tail
  change E ≤ ∫ _ in a..b,1/(N:ℝ) at e₁
  rw [intervalIntegral.integral_const,smul_eq_mul] at e₁
  have eq : fourierL1 (interval M)-fourierL1 (interval N)=2*(I+E) := by
    rw [mass,mass]; change 2*(∫ s in (0:ℝ)..b,scaledMass M s)-_=_
    dsimp only [I,E]; rw [intervalIntegral.integral_sub ((scaled_cont M).intervalIntegrable ..) ((scaled_cont N).intervalIntegrable ..),
      ← intervalIntegral.integral_add_adjacent_intervals ((scaled_cont M).intervalIntegrable 0 a) ((scaled_cont M).intervalIntegrable a b)]; ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mass N]
  apply (mul_le_mul_of_nonneg_left (abs_add_le I E) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_of_nonneg e₀]
  change _ ≤ c*(2*(∫ s in (0:ℝ)..a,scaledMass N s))+_
  calc
    _ ≤ 2*(c*(∫ s in (0:ℝ)..a,scaledMass N s)+(b-a)*(1/(N:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add cI e₁) (by norm_num)
    _ = _ := by dsimp only [a,b]; ring

private theorem shift_nat_limit (j : ℕ) :
    Tendsto (fun n : ℕ => fourierL1 (interval (n+j))-fourierL1 (interval n)) atTop (𝓝 0) := by
  let C := sharpConstant*(1+log 2)+6
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => 3*j*(sharpConstant*(log (n:ℝ)/n)+C*(n:ℝ)⁻¹)+j*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((hlog.const_mul sharpConstant).add (hinv.const_mul C) |>.const_mul (3*(j:ℝ))).add (hinv.const_mul (j:ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h := dirichlet_length_difference hn (Nat.le_add_right n j)
  simp only [Nat.cast_add,add_sub_cancel_left] at h
  rw [Real.norm_eq_abs]
  apply h.trans
  let p : AP := ⟨0,1,by decide,n⟩
  have up := (abs_le.mp (progression_log_asymptotic p hn)).2
  have e : fourierL1 (interval n) ≤ sharpConstant*log n+C := by
    change fourierL1 (interval n)-sharpConstant*log n ≤ C at up; linarith
  have nn : 0 ≤ fourierL1 (interval n) := integral_nonneg (fun _ => norm_nonneg _)
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have cmp := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*(j:ℝ)) nr (le_add_of_nonneg_right (Nat.cast_nonneg j))
  have h' := mul_le_mul cmp e nn (by positivity)
  exact (add_le_add_left h' _).trans_eq (by ring)

theorem dirichlet_fixed_shift (j : ℤ) :
    Tendsto (fun n : ℕ => fourierL1 (interval (((n:ℤ)+j).toNat))-fourierL1 (interval n)) atTop (𝓝 0) := by
  cases j with
  | ofNat j => simpa only [Int.ofNat_eq_natCast,← Nat.cast_add,Int.toNat_natCast] using shift_nat_limit j
  | negSucc j =>
    have ht : Tendsto (fun n : ℕ => n-(j+1)) atTop atTop := tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b+j+1)).mono (fun n hn => by omega))
    have h := ((shift_nat_limit (j+1)).comp ht).neg
    rw [neg_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    change -(fourierL1 (interval (n-(j+1)+(j+1)))-fourierL1 (interval (n-(j+1))))=_
    rw [Nat.sub_add_cancel hn,neg_sub]
    have hj : Int.negSucc j = -((j+1 : ℕ) : ℤ) := rfl
    have e : ((n:ℤ)+Int.negSucc j).toNat=n-(j+1) := by rw [hj]; omega
    rw [e]

end Littlewood
