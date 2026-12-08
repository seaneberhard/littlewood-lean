module

public import Littlewood.MixedDifferences

@[expose] public section

/-! Reorder the directions of a mixed integer difference. -/
namespace Littlewood

theorem coeffDiffs_perm {H J : List ℤ} (p : H.Perm J) (a : Coefficients) : coeffDiffs H a = coeffDiffs J a := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [coeffDiffs,ih]
  | swap s t H => exact coeffDiff_comm .. 
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem permute_window {Q R : List ℕ} (p : Q.Perm R) (T : ℝ) :
    ∀ H ∈ directionWindows T Q, ∃ J ∈ directionWindows T R, H.Perm J := by
  induction p with
  | nil => intro H ht; exact ⟨H,ht,.refl _⟩
  | cons q _ ih =>
    rintro H ⟨z,G,h₁,h₂,hG,rfl⟩; obtain ⟨F,hF,hGF⟩ := ih G hG
    exact ⟨_::F,⟨z,F,h₁,h₂,hF,rfl⟩,hGF.cons _⟩
  | swap q s H =>
    rintro _ ⟨u,_,hu,hu',⟨v,J,hv,hv',hJ,rfl⟩,rfl⟩
    exact ⟨_::_::J,⟨v,_,hv,hv',⟨u,J,hu,hu',hJ,rfl⟩,rfl⟩,.swap ..⟩
  | trans _ _ ih₁ ih₂ =>
    intro H hH; obtain ⟨J,hJ,h₁⟩ := ih₁ H hH; obtain ⟨F,hF,h₂⟩ := ih₂ J hJ
    exact ⟨F,hF,h₁.trans h₂⟩

end Littlewood
