import Lean_Code.Proofs.Volume.AreaMetric

/-! R2 Lemma 7.2. The upper half-plane and the parabolic projective
chart. Distances are recorded as their hyperbolic cosines. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set MeasureTheory

abbrev H := {z : XY // 0 < z.2}

def D (z w : H) := ((z.val.1-w.val.1)^2+z.val.2^2+w.val.2^2)/(2*z.val.2*w.val.2)
def K (z : XY) : XY := (z.1,z.1^2+z.2^2)
def liftK (z : H) := K z.val
def parabolic : Set XY := {z | z.1^2 < z.2}
def det (x y : XY) := x.1*y.2-x.2*y.1

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

def Form.eval (l : Form) (z : XY) := l.a*z.1+l.b*z.2+l.c
instance : CoeFun Form (fun _ => XY → ℝ) := ⟨Form.eval⟩

def poly {I : Type} (L : I → Form) : Set XY := {z | ∀ i, L i z ≤ 0}
def side {I : Type} (L : I → Form) (i : I) := {z ∈ poly L | L i z = 0}
def fan (o x y : XY) := convexHull ℝ ({o,x,y} : Set XY)
def active {I : Type} (L : I → Form) (i : I) : Prop :=
  ∃ x ∈ side L i, ∃ y ∈ side L i, x ≠ y

def bisect (o q : H) : Form where
  a := 2*q.val.1 / q.val.2 - 2*o.val.1 / o.val.2
  b := 1/o.val.2 - 1/q.val.2
  c := (o.val.1^2+o.val.2^2)/o.val.2 - (q.val.1^2+q.val.2^2)/q.val.2

structure Action (Γ : Type) [Group Γ] [MulAction Γ H] : Prop where
  iso : ∀ (γ : Γ) (z w : H), D (γ • z) (γ • w) = D z w
  free : ∀ (γ : Γ) (z : H), γ • z = z → γ = 1
  discrete : ∀ (z : H) (r : ℝ), {γ : Γ | D z (γ • z) ≤ r}.Finite
  compact : ∃ s : Set H, IsCompact s ∧ ∀ z : H, ∃ γ : Γ, γ • z ∈ s

variable (Γ : Type) [Group Γ] [MulAction Γ H]
def cell (o : H) : Set H := {z | ∀ γ : Γ, D z o ≤ D z (γ • o)}
def face (o : H) (γ : Γ) := {z ∈ cell Γ o | D z o = D z (γ • o)}
def inCell (o : H) (x : H) := ∀ γ : Γ, γ ≠ 1 → D x o < D x (γ • o)

end CFMPA.Dir
