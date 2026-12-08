module

public import Littlewood.ResidueJumps
public import Littlewood.ClusterScales

@[expose] public section

/-! Apply the grouped-jump dichotomy to an actual signed sum of
common-step progressions at every scale which resolves its support. -/
noncomputable section
open Finset Real
namespace Littlewood

private theorem all_residueMass {ι : Type*} [Fintype ι] {q : ℕ} (w r : ι → ℤ) (b : ι → ZMod q) (a : ZMod q) :
    (∑ j ∈ univ.image r,residueMass w r b j a)=∑ i,if b i=a then w i else 0 := by
  classical
  simp only [residueMass]; rw [sum_comm]; apply sum_congr rfl; intro i _
  rw [sum_eq_single (r i)]
  · simp
  · intro j _ hn; simp [Ne.symm hn]
  · intro h; exact False.elim (h (mem_image_of_mem _ (mem_univ i)))

private theorem jump_per_residue (P : ProgressionSum) (q : ℕ) (a : ZMod q) :
    (∑ i,if endpointResidue P q i=a then intervalJump P i else 0)=0 := by
  rw [Fintype.sum_prod_type]; apply sum_eq_zero; intro j _
  simp only [Fintype.sum_bool,endpointResidue,intervalJump,Bool.false_eq_true,if_true,if_false]
  split_ifs <;> omega

/-- The corrected dyadic mean of the grouped rows either beats 4/π
uniformly or the original sum is within squared error 32 k³/y of one
signed, possibly alternating, progression. -/
theorem common_step_cluster_dichotomy :
    ∃ δ : ℝ,0<δ ∧ ∀ (P : ProgressionSum) (q : ℕ) [NeZero q] (y : ℝ),
      (∀ u ∈ P,u.progression.step=q) → 0<y → (2*P.length:ℝ)/y < (activeSupport P).card →
      let f := endpointRow P q
      let E := clusterError (clusterScales (univ.image f)) y
      E ≤ 1 → ∃ (r : EndIndex P → ℤ) (R : Finset ℤ),
        (∀ i, |(f i:ℝ)-r i| *y ≤ E^2) ∧
        (∀ a ∈ R,∀ b ∈ R,a ≠ b → (E^2)⁻¹ ≤ |(a:ℝ)-b| *y) ∧
        let z := residueMass (intervalJump P) r (endpointResidue P q)
        let G := groupedScaleMean R z (fun i => (i:ℝ)*y) (E^2)⁻¹
        (∀ a ∉ R,z a=0) ∧ 4/π ≤ G ∧
        (4/π+δ ≤ G ∨ ∃ (p : AP) (ε u : ℤ), |ε|=1 ∧ |u|=1 ∧ ∀ X : Finset ℤ,
          ((∑ x ∈ X,(value P x-p.modulated ε u x)^2:ℤ):ℝ) ≤ 32*(P.length:ℝ)^3/y) := by
  classical
  obtain ⟨δ,hδ,dich⟩ := grouped_scale_dichotomy
  refine ⟨δ,hδ,?_⟩
  intro P q inst y hs hy size f E small
  let H := univ.image f
  let b := endpointResidue P q
  let w := intervalJump P
  have hE : 0 < E := clusterError_pos H hy
  have count : (Fintype.card (EndIndex P):ℝ)=2*P.length := by
    simp [EndIndex,Fintype.card_prod,mul_comm]
  obtain ⟨T,hT,cover,sep⟩ := endpoint_net H (inv_nonneg.mpr hy.le)
  have hf (i : EndIndex P) : f i ∈ H := mem_image_of_mem _ (mem_univ _)
  choose r hr hw using fun i => cover _ (hf i)
  let U := univ.image r
  let z := residueMass w r b
  let R := U.filter (fun a => z a ≠ 0)
  have zero (a : ℤ) (ha : a ∉ R) : z a=0 := by
    by_cases h : a ∈ U
    · exact not_ne_iff.mp (fun hz => ha (mem_filter.mpr ⟨h,hz⟩))
    · funext j; apply sum_eq_zero; intro i _
      have ne : r i ≠ a := fun e => h (e ▸ mem_image_of_mem r (mem_univ i))
      simp only [ne,false_and,if_false,Pi.zero_apply]
  have total : ∑ a ∈ R,z a=0 := by
    rw [sum_filter_of_ne (fun _ _ => id)]; funext a
    simpa only [Finset.sum_apply,Pi.zero_apply,all_residueMass,z,U,b,w] using jump_per_residue P q a
  have val (x : ℤ) : residuePrefix w r b x=groupedPrimitive R z x := by
    rw [residuePrefix_grouped]
    apply (sum_subset (filter_subset ..) (fun a _ ha => by change (if a ≤ x/(q:ℤ) then z a (x:ZMod q) else 0)=0; simp [zero a ha])).symm
  have disp : (∑ i,|(f i:ℝ)-r i|) ≤ (2*P.length:ℝ)/y :=
    (sum_le_sum (s := univ) (fun i _ => hw i)).trans_eq (by simp [count,div_eq_mul_inv,mul_comm])
  have nonempty : R.Nonempty := by
    apply nonempty_iff_ne_empty.mpr; intro eR
    have emptyval (x : ℤ) : residuePrefix w r b x=0 := by rw [val,eR]; simp [groupedPrimitive]
    let S := activeSupport P
    have all : S.filter (fun x => residuePrefix w f b x ≠ residuePrefix w r b x)=S := by
      apply filter_true_of_mem; intro x hx; rw [emptyval,residuePrefix_eq_value P hs]; exact (mem_activeSupport ..).mp hx
    have bd := residuePrefix_move_count w f r b S
    rw [all] at bd
    have bd' : (S.card:ℝ) ≤ ∑ i,|(f i:ℝ)-r i| := by exact_mod_cast bd
    exact (not_le_of_gt size) (bd'.trans disp)
  let l := R.min' nonempty
  let u := R.max' nonempty
  have hl : l ∈ R := min'_mem ..
  have hu : u ∈ R := max'_mem ..
  have range (a : ℤ) (ha : a ∈ R) := And.intro (min'_le R a ha) (le_max' R a ha)
  have nonzero (a : ℤ) (ha : a ∈ R) := (mem_filter.mp ha).2
  have hlt : l<u := by
    apply lt_of_le_of_ne (min'_le R u hu); intro e
    have eq : R={l} := by
      ext a; constructor
      · intro ha; exact mem_singleton.mpr (le_antisymm ((range a ha).2.trans_eq e.symm) (range a ha).1)
      · intro ha; exact (mem_singleton.mp ha) ▸ hl
    rw [eq,sum_singleton] at total; exact nonzero _ hl total
  have RT : R ⊆ T := by
    intro a ha; obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1; exact hr i
  have far (a) (ha : a ∈ R) (b') (hb : b' ∈ R) (hne : a ≠ b') : (E^2)⁻¹ ≤ |(a:ℝ)-b'| *y :=
    cluster_far ((div_lt_iff₀ hy).mp (by simpa only [one_div] using sep a (RT ha) b' (RT hb) hne))
      (clusterError_sq H (hT (RT ha)) (hT (RT hb)) hne hy)
  refine ⟨r,R,?_,far,?_⟩
  · intro i; by_cases eq : f i=r i
    · simp only [eq,sub_self,abs_zero,zero_mul]; exact sq_nonneg _
    · exact cluster_close (mul_nonneg (abs_nonneg _) hy.le) ((le_div_iff₀ hy).mp (by simpa only [one_div] using hw i))
        (clusterError_sq H (hf i) (hT (hr i)) eq hy)
  have good := dich q R z (fun i => (i:ℝ)*y) (E^2)⁻¹ l u hl hu hlt nonzero total
    (one_le_inv_iff₀.mpr ⟨by positivity,by nlinarith only [mul_le_mul small small hE.le zero_le_one]⟩)
    (fun i hi => ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (range i hi).1) hy.le,
      mul_le_mul_of_nonneg_right (by exact_mod_cast (range i hi).2) hy.le⟩)
    (fun i hi j hj hne => by rw [← sub_mul,abs_mul,abs_of_pos hy]; exact far i hi j hj hne)
  refine ⟨zero,good.1,good.2.imp_right ?_⟩
  rintro ⟨p,e,u,he,hu,fit⟩; refine ⟨p,e,u,he,hu,?_⟩
  intro X; have bound := residuePrefix_move_energy w f r b X
  have original (x : ℤ) : residuePrefix w f b x=value P x := residuePrefix_eq_value P hs x
  simp_rw [original,val,fit] at bound
  have weight : (∑ i, |w i|:ℤ)=2*P.length := by
    have one (i : EndIndex P) : |w i|=1 := by dsimp only [w,intervalJump]; split <;> split <;> norm_num
    simp [one,EndIndex,Fintype.card_prod,mul_comm]
  rw [weight] at bound
  have bound' : ((∑ x ∈ X,(value P x-p.modulated e u x)^2:ℤ):ℝ) ≤ (2*(2*P.length:ℝ))^2 * (∑ i,|(f i:ℝ)-r i|) := by exact_mod_cast bound
  exact bound'.trans ((mul_le_mul_of_nonneg_left disp (sq_nonneg _)).trans_eq (by ring))

end Littlewood
