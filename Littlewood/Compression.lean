module

public import Littlewood.Cells
public import Littlewood.Progressions

@[expose] public section

/-! The support-length conclusion of Proposition 2.18, with explicit constants.
We split Boolean cells recursively, keeping sparse holes by inclusion-exclusion. -/
noncomputable section
namespace Littlewood

private theorem intersect_family {ι : Type*} [DecidableEq ι] (d : ι → AP) (J : Finset ι)
    (p : AP) : ∃ q : AP, ∀ x, x ∈ q.points ↔ x ∈ p.points ∧ ∀ j ∈ J, x ∈ (d j).points := by
  induction J using Finset.induction_on generalizing p with
  | empty => exact ⟨p,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨r,_,hr⟩ := p.exists_intersection (d i)
    obtain ⟨q,hq⟩ := ih r
    exact ⟨q,fun x => by rw [hq,hr,Finset.mem_inter]; simp [and_assoc]⟩

def signature {ι : Type*} (I : Finset ι) (d : ι → AP) (x : ℤ) : Finset ι :=
  I.filter (fun i => x ∈ (d i).points)

/-- A bounded integer function of k progression indicators, with finite
support inside H, has a signed representation with all term lengths O(k+|H|). -/
theorem compress_patterns {ι : Type*} [DecidableEq ι] (I : Finset ι) (d : ι → AP)
    (ψ : Finset ι → ℤ) (M : ℕ) (H : Finset ℤ) (hzero : ψ ∅ = 0)
    (hM : ∀ J ⊆ I, (ψ J).natAbs ≤ M) (hsupp : ∀ x, ψ (signature I d x) ≠ 0 → x ∈ H) :
    Realized (2*(H.card+I.card+1)) (2^I.card * (M*(4*(I.card+1))^I.card))
      (fun x => ψ (signature I d x)) := by
  classical
  let k := I.card
  let N := 2*(H.card+k+1)
  let C := 4*(k+1)
  let g (J : Finset ι) (x : ℤ) := if J = signature I d x then ψ J else 0
  have hJ (J : Finset ι) (hJI : J ⊆ I) : Realized N (M*C^k) (g J) := by
    by_cases hψ : ψ J = 0
    · simpa [g,hψ] using Realized.zero N (M*C^k)
    have hne : J.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h,hzero] at hψ; contradiction
    obtain ⟨i,hi⟩ := hne
    obtain ⟨q,hq⟩ := intersect_family d J (d i)
    let holes := I \ J
    let V := survivors d holes q
    have hV (x : ℤ) : x ∈ V ↔ J = signature I d x := by
      change x ∈ q.points \ holes.biUnion _ ↔ _
      rw [Finset.mem_sdiff,hq]
      constructor
      · rintro ⟨⟨_,hx⟩,hout⟩
        ext j
        simp only [signature,Finset.mem_filter]
        exact ⟨fun hj => ⟨hJI hj,hx _ hj⟩,fun ⟨hj,hxj⟩ => by
          by_contra h; exact hout (Finset.mem_biUnion.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,h⟩,hxj⟩)⟩
      · intro hj
        have allin (j) (hm : j ∈ J) : x ∈ (d j).points :=
          (Finset.mem_filter.mp (hj ▸ hm : j ∈ signature I d x)).2
        refine ⟨⟨allin i hi,allin⟩,?_⟩
        intro bad
        obtain ⟨j,hj',hxj⟩ := Finset.mem_biUnion.mp bad
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj'
        exact h₂ (hj.symm ▸ (Finset.mem_filter.mpr ⟨h₁,hxj⟩ : j ∈ signature I d x))
    have hcard : V.card ≤ H.card := Finset.card_le_card (fun x hx =>
      hsupp x (by rwa [← (hV x).mp hx]))
    have hh : holes.card ≤ k := Finset.card_le_card Finset.sdiff_subset
    have hr := (realize_survivors d k H.card holes q hh hcard).int_mul (ψ J)
    have he : (fun x => ψ J * indicator V x) = g J := by
      funext x; simp only [indicator,hV,g]; split_ifs <;> simp
    rw [← he]
    exact hr.mono le_rfl (Nat.mul_le_mul (hM J hJI) (pow_le_pow_right₀ (show 1 ≤ C by dsimp [C]; omega) hh))
  have h := Realized.sum I.powerset g (fun J hj => hJ J (Finset.mem_powerset.mp hj))
  have he : (fun x => ∑ J ∈ I.powerset, g J x) = (fun x => ψ (signature I d x)) := by
    funext x
    have hmem : signature I d x ∈ I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset ..)
    simp [g,hmem]
  rw [he,Finset.card_powerset] at h
  exact h

def compressionCount (k : ℕ) := 2^k * (k*(4*(k+1))^k)

theorem compress_progressions (P : ProgressionSum) (H : Finset ℤ)
    (h : ∀ x, value P x ≠ 0 → x ∈ H) :
    Realized (2*(H.card+P.length+1)) (compressionCount P.length) (value P) := by
  classical
  let I := (Finset.univ : Finset (Fin P.length))
  let d (i : Fin P.length) := (P.get i).progression
  let sign (i : Fin P.length) : ℤ := if (P.get i).positive then 1 else -1
  let ψ (J : Finset (Fin P.length)) := ∑ i ∈ J, sign i
  have hsig (x : ℤ) : ψ (signature I d x) = value P x := by
    have hs : ∑ i : Fin P.length, (P.get i).value x = value P x := by
      exact Fin.sum_univ_fun_getElem P (fun p => p.value x)
    rw [← hs]
    simp only [ψ,signature,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x ∈ (d i).points <;> simp_all [Term.value,indicator,sign,d]
  have hb (J : Finset (Fin P.length)) (_ : J ⊆ I) : (ψ J).natAbs ≤ P.length := by
    have he (i) : |sign i| = 1 := by dsimp [sign]; split <;> norm_num
    have hle := Finset.abs_sum_le_sum_abs sign J
    simp only [he,Finset.sum_const,nsmul_eq_mul,mul_one] at hle
    have hh : |ψ J| ≤ (P.length:ℤ) := hle.trans (by exact_mod_cast (show J.card ≤ P.length by simpa using Finset.card_le_univ J))
    exact_mod_cast (show ((ψ J).natAbs:ℤ) ≤ P.length by simpa using hh)
  have hr := compress_patterns I d ψ P.length H (by simp [ψ]) hb (fun x hx => h x (hsig x ▸ hx))
  simpa [hsig,I,compressionCount] using hr

/-- Split every term of length at most mN into m residue classes, each with
at most N elements. The value of the progression sum is preserved exactly. -/
theorem chop_progressions (P : ProgressionSum) (N m : ℕ) (hm : 0 < m)
    (hlen : ∀ t ∈ P, t.progression.length ≤ m*N) :
    Realized N (P.length*m) (value P) := by
  have one (p : AP) (hp : p.length ≤ m*N) : Realized N m (indicator p.points) := by
    obtain ⟨U,hd,hsub,hs⟩ := p.split_classes m hm
    have hlen (j) : (U j).length ≤ N := by
      by_cases hj : (U j).points.Nonempty
      · have he := Finset.inter_eq_right.mpr (hsub j)
        have h := overlap_spacing p (U j) (he.symm ▸ hj)
        have heq : p.step.lcm (m*p.step) = m*p.step := Nat.dvd_antisymm (Nat.lcm_dvd (by simp) dvd_rfl) (Nat.dvd_lcm_right _ _)
        rw [he,(U j).card_points,hd j,heq] at h
        have hs' : (0:ℤ) < p.step := by exact_mod_cast p.step_pos
        push_cast at h
        have h' : (((U j).length:ℤ)-1)*m ≤ (p.length:ℤ)-1 := by
          apply (mul_le_mul_iff_left₀ hs').mp; linarith
        by_contra! hbad
        have hh : (N:ℤ) ≤ (U j).length-1 := by omega
        have h'' := mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg m)
        have hsize : (p.length:ℤ) ≤ (m:ℤ)*N := by exact_mod_cast hp
        linarith
      · have := (U j).card_points
        rw [Finset.not_nonempty_iff_eq_empty.mp hj,Finset.card_empty] at this; omega
    have hh := Realized.sum (Finset.univ : Finset (Fin m)) (fun j => indicator (U j).points)
      (fun j _ => (Realized.single (U j)).mono (hlen j) le_rfl)
    simpa [hs] using hh
  induction P with
  | nil => exact Realized.zero _ _
  | cons t P ih =>
    have ht := one t.progression (hlen t (by simp))
    have hr := ih (fun s hs => hlen s (by simp [hs]))
    have term : Realized N m t.value := by
      rcases t with ⟨b,p⟩; cases b
      · convert ht.neg using 1; funext x; simp [Term.value]
      · convert ht using 1; funext x; simp [Term.value]
    change Realized N ((P.length+1)*m) (fun x => t.value x + value P x)
    rw [add_mul,one_mul,Nat.add_comm]; exact term.add hr

end Littlewood
