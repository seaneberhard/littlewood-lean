module

public import Littlewood.DiagramMixedFaces

@[expose] public section

/-! The three joint laws in Proposition 4.13(b). A single change of the
Haar circle variable works for both components, with a fixed optional exchange. -/
noncomputable section
open MeasureTheory Polynomial Finset
open scoped Classical
namespace Littlewood.Diagrams

inductive FaceModel where
  | chordOne
  | equalChords
  | complementary
  deriving DecidableEq

def FaceModel.other (model : FaceModel) (v : Torus) : ℝ :=
  match model with
  | .chordOne => 1
  | .equalChords => ‖1-fourier 1 v‖
  | .complementary => ‖1+fourier 1 v‖

@[fun_prop] theorem FaceModel.other_continuous (model : FaceModel) : Continuous model.other := by
  cases model with
  | chordOne => exact continuous_const
  | equalChords => exact (continuous_const.sub (fourier 1).continuous).norm
  | complementary => exact (continuous_const.add (fourier 1).continuous).norm

def FaceModel.Law (model : FaceModel) (f g : Torus → ℝ) : Prop :=
  ∃ τ : Torus → Torus, MeasurePreserving τ torusHaar torusHaar ∧
    ((∀ v, f v=‖1-fourier 1 (τ v)‖ ∧ g v=model.other (τ v)) ∨
     (∀ v, g v=‖1-fourier 1 (τ v)‖ ∧ f v=model.other (τ v)))

private inductive LinearShape where | unit | minus | plus
  deriving DecidableEq

private def LinearShape.value (s : LinearShape) (z : ℂ) : ℝ :=
  match s with
  | .unit => 1
  | .minus => ‖1-z‖
  | .plus => ‖1+z‖

private theorem signed_shape {a b : ℤ} (ha : a=0 ∨ a=1 ∨ a= -1) (hb : b=0 ∨ b=1 ∨ b= -1)
    (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ shape : LinearShape, (a ≠ 0 ∧ b ≠ 0 → shape ≠ .unit) ∧
      ∀ z : ℂ, ‖z‖=1 → ‖(a:ℂ)+b*z‖=shape.value z := by
  have minus (z : ℂ) : ‖-1+z‖=‖1-z‖ := by rw [← norm_neg]; congr 1; ring
  have plus (z : ℂ) : ‖-1+-z‖=‖1+z‖ := by rw [← norm_neg]; congr 1; ring
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · simp at nz
  · exact ⟨.unit,by simp,fun z hz => by simp [LinearShape.value,hz]⟩
  · exact ⟨.unit,by simp,fun z hz => by simp [LinearShape.value,hz]⟩
  · exact ⟨.unit,by simp,fun z hz => by simp [LinearShape.value,hz]⟩
  · exact ⟨.plus,by decide,fun z _ => by simp [LinearShape.value]⟩
  · exact ⟨.minus,by decide,fun z _ => by simp [LinearShape.value,sub_eq_add_neg]⟩
  · exact ⟨.unit,by simp,fun z hz => by simp [LinearShape.value,hz]⟩
  · exact ⟨.minus,by decide,fun z _ => by simpa [LinearShape.value] using minus z⟩
  · exact ⟨.plus,by decide,fun z _ => by simpa [LinearShape.value] using plus z⟩

private theorem phase_rotation {d : ℕ} (hd : 0<d) (flip : Bool) :
    ∃ τ : Torus → Torus, MeasurePreserving τ torusHaar torusHaar ∧
      ∀ v, fourier 1 (τ v)=if flip then -fourier (d:ℤ) v else fourier (d:ℤ) v := by
  have mp := Measure.measurePreserving_zsmul torusHaar (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne')
  have ch (v : Torus) : fourier 1 ((d:ℤ) • v)=fourier (d:ℤ) v := by simp only [fourier_apply,one_zsmul]
  cases flip
  · exact ⟨_,mp,ch⟩
  · let half : Torus := ((1/2:ℝ):Torus)
    refine ⟨(fun v => (d:ℤ) • v+half),(measurePreserving_add_right torusHaar half).comp mp,?_⟩
    intro v
    have e : fourier 1 ((d:ℤ) • v+half)= -fourier 1 ((d:ℤ) • v) := shift_character (fun _ => (d:ℤ) • v)
    rw [e,ch]; rfl

private theorem shape_models {d : ℕ} (hd : 0<d) (s t : LinearShape) (bin : s ≠ .unit ∨ t ≠ .unit) :
    ∃ m : FaceModel, m.Law (fun v => s.value (fourier (d:ℤ) v)) (fun v => t.value (fourier (d:ℤ) v)) := by
  have ordered (s t : LinearShape) (sbin : s ≠ .unit) :
      ∃ (m : FaceModel) (τ : Torus → Torus), MeasurePreserving τ torusHaar torusHaar ∧
        ∀ v, s.value (fourier (d:ℤ) v)=‖1-fourier 1 (τ v)‖ ∧ t.value (fourier (d:ℤ) v)=m.other (τ v) := by
    cases s with
    | unit => contradiction
    | minus =>
      obtain ⟨τ,mp,ch⟩ := phase_rotation hd false
      cases t
      · exact ⟨.chordOne,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch]⟩
      · exact ⟨.equalChords,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch]⟩
      · exact ⟨.complementary,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch]⟩
    | plus =>
      obtain ⟨τ,mp,ch⟩ := phase_rotation hd true
      cases t
      · exact ⟨.chordOne,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch]⟩
      · exact ⟨.complementary,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch,sub_eq_add_neg]⟩
      · exact ⟨.equalChords,τ,mp,fun v => by simp [LinearShape.value,FaceModel.other,ch]⟩
  rcases bin with sbin|tbin
  · obtain ⟨m,τ,mp,law⟩ := ordered s t sbin; exact ⟨m,τ,mp,Or.inl law⟩
  · obtain ⟨m,τ,mp,law⟩ := ordered t s tbin; exact ⟨m,τ,mp,Or.inr law⟩

/-- Classify two linear forms in a common nonconstant character with
coefficients in {−1,0,1}. One of the forms must be a binomial. -/
theorem linear_face_models {d : ℕ} (hd : 0<d) {a b c e : ℤ}
    (ha : a=0 ∨ a=1 ∨ a= -1) (hb : b=0 ∨ b=1 ∨ b= -1)
    (hc : c=0 ∨ c=1 ∨ c= -1) (he : e=0 ∨ e=1 ∨ e= -1)
    (first : a ≠ 0 ∨ b ≠ 0) (second : c ≠ 0 ∨ e ≠ 0) (bin : (a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ e ≠ 0)) :
    ∃ m : FaceModel, m.Law (fun v => ‖(a:ℂ)+b*fourier (d:ℤ) v‖) (fun v => ‖(c:ℂ)+e*fourier (d:ℤ) v‖) := by
  obtain ⟨s,sbin,ss⟩ := signed_shape ha hb first
  obtain ⟨t,tbin,ts⟩ := signed_shape hc he second
  obtain ⟨m,τ,mp,law⟩ := shape_models hd s t (bin.imp sbin tbin)
  have f (v : Torus) := ss (fourier (d:ℤ) v) (norm_character ..)
  have g (v : Torus) := ts (fourier (d:ℤ) v) (norm_character ..)
  exact ⟨m,τ,mp,by simpa only [f,g] using law⟩

end Littlewood.Diagrams
