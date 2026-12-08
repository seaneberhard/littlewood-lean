module

public import Littlewood.StripCoordinates
public import Littlewood.DiagramFaceFloors

@[expose] public section

/-! The extreme coefficient of an extra row sum survives both ray terms.
This permits arbitrary complex coefficients in degrees zero and one. -/
noncomputable section
open Finset Polynomial MeasureTheory Real
open scoped Classical
namespace Littlewood.Diagrams.Strip

theorem row_mean (S : Finset ℤ) (ne : S.Nonempty) (off : ∀ m ∈ S,m ≠ 0 ∧ m ≠ 1) (a b : ℂ) :
    let f (v : Torus) := ‖rowSum S v+a+b*fourier 1 v‖^2
    finiteLog torusHaar f ∧ 1 ≤ geometricMean torusHaar f := by
  intro f
  let I := insert 0 (insert 1 S)
  have nI : I.Nonempty := ⟨0,mem_insert_self ..⟩
  let l := I.min' nI; let h := I.max' nI
  let k (m : ℤ) := (m-l).toNat
  let c (m : ℤ) : ℂ := if m=0 then a else if m=1 then b else 1
  let P : ℂ[X] := ∑ m ∈ I,Polynomial.monomial (k m) (c m)
  have lc (m : ℤ) (hm : m ∈ I) : l ≤ m := I.min'_le m hm
  have hc (m : ℤ) (hm : m ∈ I) : m ≤ h := I.le_max' m hm
  have ic (m : ℤ) (hm : m ∈ I) : (k m:ℤ)=m-l := Int.toNat_of_nonneg (sub_nonneg.mpr (lc m hm))
  have cf (m : ℤ) (hm : m ∈ I) : P.coeff (k m)=c m := by
    dsimp only [P]; rw [finsetSum_coeff,sum_eq_single m,coeff_monomial,Finsupp.single_eq_same]
    · intro j hj ne
      have z : k j ≠ k m := fun e => by have := ic m hm; have := ic j hj; omega
      simp [coeff_monomial,z,eq_comm]
    · exact fun no => (no hm).elim
  have lm : l ∈ I := min'_mem ..; have hm : h ∈ I := max'_mem ..
  have ext : P.coeff 0=1 ∨ P.leadingCoeff=1 := by
    obtain ⟨d,hd⟩ := ne
    have dn := off d hd
    have di : d ∈ I := mem_insert_of_mem (mem_insert_of_mem hd)
    by_cases low : l<0
    · left; rw [show 0=k l by simp [k],cf l lm]; simp [c,low.ne,show l ≠ 1 by omega]
    · have hh : 1<h := by have := lc d di; have := hc d di; omega
      have top : P.coeff (k h)=1 := by rw [cf h hm]; simp [c,hh.ne',show h ≠ 0 by omega]
      have deg : P.natDegree ≤ k h := by
        apply natDegree_sum_le_of_forall_le; intro m mm
        apply (natDegree_monomial_le ..).trans; dsimp [k]; have := hc m mm; omega
      have eq := le_antisymm deg (le_natDegree_of_ne_zero (by rw [top]; exact one_ne_zero))
      exact Or.inr (by rw [← coeff_natDegree,eq,top])
  have nz : P ≠ 0 := fun z => by rcases ext with e|e <;> simp [z] at e
  have eval (v : Torus) : fourier l v*P.eval (fourier 1 v)=rowSum S v+a+b*fourier 1 v := by
    dsimp only [P]; rw [eval_finsetSum,mul_sum]
    have term (m) (hm : m ∈ I) : fourier l v*(Polynomial.monomial (k m) (c m)).eval (fourier 1 v)=c m*fourier m v := by
      rw [eval_monomial,← character_nat,ic m hm]
      have eq : fourier l v*fourier (m-l) v=fourier m v := by rw [← fourier_add]; congr 2; omega
      rw [← eq]; ring
    rw [sum_congr rfl term]
    have z : (0:ℤ) ∉ S := fun h => (off _ h).1 rfl
    have o : (1:ℤ) ∉ S := fun h => (off _ h).2 rfl
    dsimp only [I]; rw [sum_insert (by simp [z]),sum_insert o]
    have terms (m) (hm : m ∈ S) : c m*fourier m v=fourier m v := by simp [c,(off m hm).1,(off m hm).2]
    rw [sum_congr rfl terms]; simp [rowSum,c,fourier_zero]; ring
  let F (v : Torus) := ‖P.eval (fourier 1 v)‖
  have fn (v : Torus) : f v=F v^2 := by dsimp only [f,F]; rw [← eval,norm_mul,norm_character,one_mul]
  have data := polynomial_log_mean P nz
  have good : finiteLog torusHaar F := ⟨data.1.mono fun v hv => norm_pos_iff.mpr hv,data.2.1⟩
  have fg : finiteLog torusHaar f := by
    refine ⟨good.1.mono fun v hv => fn v ▸ sq_pos_of_pos hv,?_⟩
    simp_rw [fn,log_pow]; exact good.2.const_mul 2
  refine ⟨fg,?_⟩
  have ge : 1 ≤ geometricMean torusHaar F := by
    rw [geometricMean,if_pos good]
    have lower := extreme_coefficients_le_mahler P nz
    rcases ext with e|e
    · exact (by simpa [e] using le_max_right ‖P.leadingCoeff‖ ‖P.coeff 0‖ : (1:ℝ) ≤ _).trans lower
    · exact (by simpa [e] using le_max_left ‖P.leadingCoeff‖ ‖P.coeff 0‖ : (1:ℝ) ≤ _).trans lower
  rw [show f=(fun v => F v^2) from funext fn,geometricMean_square (.of_forall fun _ => norm_nonneg _)]
  nlinarith only [ge,sq_nonneg (geometricMean torusHaar F-1)]

/-- When two extra rows are present, both extremal coefficients are one.
The endpoint matrix then gains a term linear in the regularization scale. -/
theorem row_two (S : Finset ℤ) (many : 1<S.card) {s : ℝ} (sp : 0<s) :
    1+s+s^2/2 ≤ geometricMean torusHaar (fun v => s^2+‖rowSum S v‖^2) := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  have sn : S.Nonempty := ⟨a,ha⟩
  let l := S.min' sn
  let h := S.max' sn
  let k (m : ℤ) := (m-l).toNat
  let n := k h
  have ic (m : ℤ) (hm : m ∈ S) : (k m:ℤ)=m-l := Int.toNat_of_nonneg (sub_nonneg.mpr (S.min'_le _ hm))
  have np : 0<n := by
    have l1 := S.min'_le _ ha; have l2 := S.min'_le _ hb; have h1 := S.le_max' _ ha; have h2 := S.le_max' _ hb
    dsimp only [n,k,h,l]; omega
  let P : ℂ[X] := ∑ m ∈ S,X^(k m)
  have coeff (m : ℤ) (hm : m ∈ S) : P.coeff (k m)=1 := by
    dsimp only [P]; rw [finsetSum_coeff,sum_eq_single m,coeff_X_pow]; simp
    · intro j hj diff
      have kn : k j ≠ k m := fun e => by have := ic j hj; have := ic m hm; omega
      simp [coeff_X_pow,kn,Ne.symm kn]
    · simp [hm]
  have pn := coeff h (max'_mem ..)
  have p0 : P.eval 0=1 := by have z := coeff l (min'_mem ..); simpa [k,coeff_zero_eq_eval_zero] using z
  have deg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le; intro m hm
    simpa only [natDegree_X_pow] using (show k m ≤ n by have := S.le_max' _ hm; dsimp only [n,k,h]; omega)
  have signal (v : Torus) : fourier l v*P.eval (fourier 1 v)=rowSum S v := by
    dsimp only [P,rowSum]; rw [eval_finsetSum,mul_sum]; apply sum_congr rfl; intro m hm
    rw [eval_pow,eval_X,← character_nat,← fourier_add,ic m hm]; congr 2; omega
  have qn : (C (s:ℂ)).coeff n=0 := by simp [coeff_C,np.ne',Ne.symm np.ne']
  have rs : ‖(s:ℂ)‖=s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
  have gain := reflected_trace_bound P (C (s:ℂ)) deg (by simp)
  dsimp only at gain
  change P.coeff n=1 at pn
  rw [p0,pn,eval_C,qn] at gain
  simp only [map_one,map_zero,Complex.conj_ofReal,norm_zero,norm_one,norm_neg,mul_zero,zero_add,
    mul_neg,mul_one,neg_neg,rs] at gain
  have eq : polynomialSquare P+polynomialSquare (C (s:ℂ))=(fun v => s^2+‖rowSum S v‖^2) := by
    funext v; change ‖P.eval (fourier 1 v)‖^2+‖(C (s:ℂ)).eval (fourier 1 v)‖^2=_
    rw [← signal v,norm_mul,norm_character,one_mul,eval_C,rs,add_comm]
  rw [eq] at gain; linarith only [gain]

end Littlewood.Diagrams.Strip
