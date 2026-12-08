module

public import Littlewood.DefectSequence
public import Littlewood.SingularLimit
public import Littlewood.LimitMarginals

@[expose] public section

/-! The signed defects as characters of one fixed torus. Translation
of the core contributes a common unit phase, removed before taking
the difference of norms. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Littlewood

abbrev DefectIndex (a b : ℕ) := Bool ⊕ (Fin a ⊕ Fin b)

def DefectSequence.frequencies {a b : ℕ} (D : DefectSequence a b) (n : ℕ) : DefectIndex a b → ℤ
  | .inl false => (D.cores n).step
  | .inl true => (D.cores n).length*(D.cores n).step
  | .inr (.inl j) => ((D.added n).symm j).val-(D.cores n).first
  | .inr (.inr j) => ((D.removed n).symm j).val-(D.cores n).first

def endpointChord {a b : ℕ} (i : Bool) : C(UnitAddTorus (DefectIndex a b),ℂ) :=
  ⟨fun x => 1-fourier 1 (x (.inl i)),continuous_const.sub ((fourier 1).continuous.comp (continuous_apply _))⟩

def defectCharacters (a b : ℕ) : C(UnitAddTorus (DefectIndex a b),ℂ) :=
  ⟨fun x => (∑ j : Fin a,fourier 1 (x (.inr (.inl j))))-∑ j : Fin b,fourier 1 (x (.inr (.inr j))),
    (continuous_finsetSum univ (fun (j : Fin a) _ => (fourier 1).continuous.comp (continuous_apply (Sum.inr (Sum.inl j) : DefectIndex a b)))).sub
      (continuous_finsetSum univ (fun (j : Fin b) _ => (fourier 1).continuous.comp (continuous_apply (Sum.inr (Sum.inr j) : DefectIndex a b))))⟩

def defectIncrement {a b : ℕ} (x : UnitAddTorus (DefectIndex a b)) : ℝ :=
  normIncrement (endpointChord true x) (endpointChord false x) (defectCharacters a b x)

private theorem positive_difference (A B : Finset ℤ) (x : Torus) :
    positiveSum A x-positiveSum B x=(∑ k ∈ A \ B,fourier k x)-∑ k ∈ B \ A,fourier k x := by
  simp only [positiveSum,trigPoly_apply,one_mul]
  have a := sum_sdiff (f := fun k => fourier k x) (inter_subset_left : A ∩ B ⊆ A)
  have b := sum_sdiff (f := fun k => fourier k x) (inter_subset_right : A ∩ B ⊆ B)
  have h₁ : A \ (A ∩ B)=A \ B := by ext; simp
  have h₂ : B \ (A ∩ B)=B \ A := by ext; simp
  rw [h₁] at a; rw [h₂] at b; linear_combination b-a

private theorem translate_defects {k : ℕ} (S : Finset ℤ) (e : S ≃ Fin k) (a : ℤ) (x : Torus) :
    fourier a x*(∑ j : Fin k,fourier (((e.symm j).val)-a) x)=∑ n ∈ S,fourier n x := by
  rw [mul_sum]
  have h := Equiv.sum_comp e.symm (fun n : S => fourier n.val x)
  apply (sum_congr rfl (fun j _ => show fourier a x*fourier ((e.symm j).val-a) x=fourier (e.symm j).val x by
    rw [← fourier_add]; simp)).trans
  exact h.trans (by simpa only [Finset.univ_eq_attach] using Finset.sum_attach S (fun j => fourier j x))

theorem DefectSequence.increment_identity {a b : ℕ} (D : DefectSequence a b) (n : ℕ) :
    (∫ x : Torus,defectIncrement (fun i => D.frequencies n i • x) ∂AddCircle.haarAddCircle)=
      fourierL1 (D.sets n)-fourierL1 (interval (D.cores n).length) := by
  let A := D.sets n
  let p := D.cores n
  let v := D.frequencies n
  have hstep : (p.step:ℤ) ≠ 0 := by exact_mod_cast p.step_pos.ne'
  have hpres := Measure.measurePreserving_zsmul (AddCircle.haarAddCircle : Measure Torus) hstep
  have nz := hpres.quasiMeasurePreserving.ae nonzero_character_ae
  have id (x : Torus) (hz : 1-fourier 1 ((p.step:ℤ) • x) ≠ 0) :
      defectIncrement (fun i => v i • x)=‖positiveSum A x‖-‖positiveSum p.points x‖ := by
    let z := fourier (p.step:ℤ) x
    let f := fourier p.first x
    let g := ∑ j ∈ range p.length,z^j
    let d := defectCharacters a b (fun i => v i • x)
    have scale (k : ℤ) : fourier 1 (k • x)=fourier k x := by simp [fourier_apply]
    have powid : fourier ((p.length:ℤ)*p.step) x=z^p.length := by
      calc
        _ = fourier (p.length:ℤ) ((p.step:ℤ) • x) := by simp only [fourier_apply,mul_smul]
        _ = _ := by rw [character_nat,scale]
    have den : endpointChord false (fun i => v i • x)=1-z := by change 1-fourier 1 ((p.step:ℤ) • x)=1-z; rw [scale]
    have num : endpointChord true (fun i => v i • x)=1-z^p.length := by change 1-fourier 1 (((p.length:ℤ)*p.step) • x)=_; rw [scale,powid]
    rw [scale] at hz
    have frac : (1-z^p.length)/(1-z)=g := by apply (div_eq_iff hz).mpr; dsimp only [g]; linear_combination -(geom_sum_mul z p.length).symm
    have add := translate_defects _ (D.added n) p.first x
    have del := translate_defects _ (D.removed n) p.first x
    have phase : f*d=positiveSum A x-positiveSum p.points x := by
      change f*((∑ j : Fin a,fourier 1 ((v (.inr (.inl j))) • x))-∑ j : Fin b,fourier 1 ((v (.inr (.inr j))) • x))=_
      simp_rw [scale]; rw [mul_sub,positive_difference]; exact congrArg₂ (·-·) add del
    have core : positiveSum p.points x=f*g := progression_geom_sum p x
    have full : positiveSum A x=f*(g+d) := by rw [mul_add,phase,← core]; abel
    change normIncrement _ _ _=_; rw [normIncrement,num,den,frac,full,core,norm_mul,norm_mul,norm_character,one_mul,one_mul]
  have nn (S : Finset ℤ) := (positiveSum S).continuous.norm.integrable_of_hasCompactSupport (μ := torusHaar) (HasCompactSupport.of_compactSpace _)
  rw [← fourierL1_AP (D.cores n),← mass_positiveSum,← mass_positiveSum,← integral_sub (nn A) (nn p.points)]
  exact integral_congr_ae (nz.mono (fun x hx => id x hx))

end Littlewood
