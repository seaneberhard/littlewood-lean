module

public import Littlewood.QuadratureNodes

@[expose] public section

/-! The explicit right side of (4.11). The variable T denotes t²,
and u denotes the squared chord. The scaled numerator D·Y is the
larger root of X²−S X+D²a²b². -/
noncomputable section
open Real Finset
namespace Littlewood.Diagrams.Quadrature

def time (later : Bool) : ℝ := if later then 128/(27*exp 1) else 27/(8*exp 1)
def offset (equal : Bool) : ℝ := if equal then 1/4 else 7/2
def slope (equal : Bool) : ℝ := if equal then 4 else 5/3
def extra (equal : Bool) : ℝ := if equal then 1.85 else 3.2
def correction (equal boost : Bool) : ℝ := if boost then (if equal then 1/4 else 1) else 0
def secondSq (equal : Bool) (u : ℝ) : ℝ := if equal then u else 1

def largeRoot (S P : ℝ) : ℝ := (S+sqrt (S^2-4*P))/2

def nodeValue (equal boost : Bool) (T u : ℝ) : ℝ :=
  let v := secondSq equal u
  let D := T+offset equal+slope equal*u
  let g := correction equal boost
  largeRoot (D*(T+u+v)-g*T) (D^2*u*v)

/-- The function `nodeValue` is D times the larger root Y from Proposition
2.31(c), at r² = T(1−g/D), a² = u and b² = secondSq equal u. -/
theorem nodeValue_as_scaled_root (equal boost : Bool) {T u : ℝ} (hT : 0<T) (hu : 0 ≤ u) :
    let D := T+offset equal+slope equal*u
    let g := correction equal boost
    let v := secondSq equal u
    nodeValue equal boost T u=D*largeRoot (T*(1-g/D)+u+v) (u*v) := by
  intro D g v
  have hd : 0<D := by dsimp only [D]; cases equal <;> norm_num [offset,slope] <;> linarith only [hT,hu]
  let S := T*(1-g/D)+u+v
  have scale : D*(T+u+v)-g*T=D*S := by dsimp only [S]; field_simp; ring
  change largeRoot (D*(T+u+v)-g*T) (D^2*u*v)=D*largeRoot S (u*v)
  rw [scale]
  dsimp only [largeRoot]
  rw [show (D*S)^2-4*(D^2*u*v)=D^2*(S^2-4*(u*v)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]
  ring

def dMean (equal : Bool) (T : ℝ) : ℝ :=
  let p := T+offset equal
  let q := slope equal
  (p+2*q+sqrt (p*(p+4*q)))/2

def root8 (v : ℝ) := sqrt (sqrt (sqrt v))
def root4 (v : ℝ) := sqrt (sqrt v)
def inflation : ℝ := root4 (1+(2/3:ℝ)^16)

def zeta (equal boost : Bool) (T : ℝ) : ℝ :=
  root8 (∏ j : Fin 8,nodeValue equal boost T (chordNodeSq j)) / (T*dMean equal T*inflation)

def correctedZeta (equal boost later : Bool) : ℝ :=
  let T := (time later)^2
  zeta equal boost T + (if boost then extra equal/dMean equal T else 0)

/-- Squaring gives a certificate for a lower bound on the larger root. -/
private theorem root_cert {S P r : ℝ} (cert : r^2-S*r+P ≤ 0) : r ≤ largeRoot S P := by
  have e : (2*r-S)^2 ≤ S^2-4*P := by nlinarith only [cert]
  have nn := (sq_nonneg (2*r-S)).trans e
  have upper : 2*r-S ≤ sqrt (S^2-4*P) := by
    have h := Real.sq_sqrt nn; have h' := Real.sqrt_nonneg (S^2-4*P)
    nlinarith only [e,h,h',sq_nonneg (2*r-S-sqrt (S^2-4*P))]
  dsimp [largeRoot]; linarith

theorem node_cert (equal boost : Bool) {TL TU T l u v r : ℝ} (t : TL ≤ T ∧ T ≤ TU)
    (bounds : l ≤ u ∧ u ≤ v) (hTL : 0 ≤ TL) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (cert : r^2-((TL+offset equal+slope equal*l)*(TL+l+secondSq equal l)-correction equal boost*TU)*r+
      (TU+offset equal+slope equal*v)^2*v*secondSq equal v ≤ 0) : r ≤ nodeValue equal boost T u := by
  have op : 0 ≤ offset equal := by cases equal <;> norm_num [offset]
  have qp : 0 ≤ slope equal := by cases equal <;> norm_num [slope]
  have gp : 0 ≤ correction equal boost := by cases equal <;> cases boost <;> norm_num [correction]
  have mu : Monotone (secondSq equal) := by cases equal <;> intro a b h <;> simp [secondSq,h]
  have vl : 0 ≤ secondSq equal l := by cases equal <;> simp [secondSq,hl]
  have tp := hTL.trans t.1
  have up := hl.trans bounds.1
  have dL := add_nonneg (add_nonneg hTL op) (mul_nonneg qp hl)
  have dP := add_nonneg (add_nonneg tp op) (mul_nonneg qp up)
  have s : (TL+offset equal+slope equal*l)*(TL+l+secondSq equal l)-correction equal boost*TU ≤
      (T+offset equal+slope equal*u)*(T+u+secondSq equal u)-correction equal boost*T := by gcongr <;> first | positivity | exact t.1 | exact t.2 | exact bounds.1 | exact mu bounds.1
  have p : (T+offset equal+slope equal*u)^2*u*secondSq equal u ≤ (TU+offset equal+slope equal*v)^2*v*secondSq equal v := by
    have vu := vl.trans (mu bounds.1)
    have vp := up.trans bounds.2
    have tu := tp.trans t.2
    gcongr <;> first | positivity | exact t.2 | exact bounds.2 | exact mu bounds.2
  apply root_cert
  linarith only [cert,mul_le_mul_of_nonneg_right s hr,p]

theorem mean_upper {equal : Bool} {T U d : ℝ} (ht : 0 ≤ T ∧ T ≤ U) (hd : 0 ≤ 2*d-(U+offset equal)-2*slope equal)
    (cert : (U+offset equal)*(U+offset equal+4*slope equal) ≤ (2*d-(U+offset equal)-2*slope equal)^2) : dMean equal T ≤ d := by
  have o : 0 ≤ offset equal := by cases equal <;> norm_num [offset]
  have q : 0 ≤ slope equal := by cases equal <;> norm_num [slope]
  have t := ht.1
  have u := t.trans ht.2
  have e : (T+offset equal)*(T+offset equal+4*slope equal) ≤ (U+offset equal)*(U+offset equal+4*slope equal) := by gcongr <;> first | positivity | exact ht.2
  have h := (sqrt_le_left hd).mpr (e.trans cert)
  dsimp only [dMean]; linarith only [h,ht.2]

theorem root8_lower {a v : ℝ} (h : a^8 ≤ v) : a ≤ root8 v := by
  apply Real.le_sqrt_of_sq_le; apply Real.le_sqrt_of_sq_le; apply Real.le_sqrt_of_sq_le
  convert h using 1; ring

theorem inflation_bound : 0 < inflation ∧ inflation ≤ 1.000381 := by
  constructor
  · dsimp [inflation,root4]; positivity
  · unfold inflation root4; apply (sqrt_le_left (by norm_num)).mpr; apply (sqrt_le_left (by norm_num)).mpr; norm_num

end Littlewood.Diagrams.Quadrature
