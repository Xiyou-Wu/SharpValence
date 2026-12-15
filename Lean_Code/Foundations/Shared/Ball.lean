import Lean_Code.Foundations.Shared.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! R1 §§1–3. One ordered copy of each simplex, in barycentric realization. -/
noncomputable section
namespace CFMP7.Ball
open Spec
open scoped Classical
abbrev Tet (V : Type) := Fin 4 → V
abbrev V3 := Fin 3 → ℝ
variable {V : Type} [Fintype V]

structure Complex (V : Type) where
  blocks : Finset (Tet V)
  simple : ∀ t ∈ blocks, Function.Injective t
  once : ∀ s ∈ blocks, ∀ t ∈ blocks, Set.range s = Set.range t → s = t

def contains (t : Tet V) (x y : V) := x ∈ Set.range t ∧ y ∈ Set.range t
def face (D : Complex V) (x y z : V) :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ t ∈ D.blocks, contains t x y ∧ z ∈ Set.range t
def outer (D : Complex V) (x y z : V) :=
  face D x y z ∧ ∃! t, t ∈ D.blocks ∧ contains t x y ∧ z ∈ Set.range t
def rim (D : Complex V) (x y : V) := ∃ z, outer D x y z
def inner (D : Complex V) (x y : V) :=
  x ≠ y ∧ (∃ t ∈ D.blocks, contains t x y) ∧ ¬rim D x y
def valence (D : Complex V) (x y : V) :=
  (D.blocks.filter fun t => contains t x y).card

def body (D : Complex V) : Set (V → ℝ) :=
  {u | (∀ v, 0 ≤ u v) ∧ (∑ v, u v) = 1 ∧
    ∃ t ∈ D.blocks, ∀ v, u v ≠ 0 → v ∈ Set.range t}

def oriented (t : Tet V) (x y z : V) :=
  ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧
    t (σ 0) = x ∧ t (σ 1) = y ∧ t (σ 2) = z

def Qualified (D : Complex V) : Prop :=
  Nonempty (↥(body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) ∧
  (∀ x, ∃ y z, outer D x y z) ∧
  (∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s →
    ∀ x y z, oriented t x y z → ¬oriented s x y z) ∧
  ∀ x y, inner D x y → 7 ≤ valence D x y

def dot (p q : V3) := ∑ i, p i * q i
def lift (p : V3) : V4 := ![1, p 0, p 1, p 2]
def normal (p : V3) : V4 := fun i => lift p i / Real.sqrt (dot p p - 1)
def det4 (p q r s : V4) := Matrix.det (Matrix.of ![p,q,r,s])
def A (p : V → V3) (t : Tet V) :=
  det4 (normal (p (t 0))) (normal (p (t 1))) (normal (p (t 2))) (normal (p (t 3)))
def X (p : V → V3) (x y : V) := -lorentz (normal (p x)) (normal (p y))

def Representative (D : Complex V) (p : V → V3) : Prop :=
  (∀ x, 1 < dot (p x) (p x)) ∧
  (∀ x y, x ≠ y → if rim D x y then X p x y = 1 else 1 < X p x y) ∧
  ∀ t ∈ D.blocks, ∀ x y z, oriented t x y z → outer D x y z →
    let side := fun w => det4 (lift (p x)) (lift (p y)) (lift (p z)) (lift w)
    0 < side 0 ∧ ∀ w, w ≠ x → w ≠ y → w ≠ z → 0 < side (p w)

def Packing : Prop :=
  ∀ (V : Type) [Fintype V] (D : Complex V), Qualified D → ∃ p, Representative D p

abbrev Pair := Fin 3 × Bool

def axes (t : Tet V) (a : Pair) : Tet V :=
  let v : Tet V := ![![t 0,t 1,t 2,t 3], ![t 0,t 2,t 3,t 1],
    ![t 0,t 3,t 1,t 2]] a.1
  if a.2 then ![v 2,v 3,v 0,v 1] else v

def Inside (D : Complex V) (t : Tet V) (i : Fin 3) : Prop :=
  let v := axes t (i,false)
  inner D (v 0) (v 1) ∧ inner D (v 2) (v 3)

abbrev Frames := Pair → Matrix (Fin 4) (Fin 4) ℝ
def transformed (p : V → V3) (R : Frames) (a : Pair) (x : V) :=
  (R a).mulVec (normal (p x))

def Concentric (D : Complex V) (t : Tet V) (p : V → V3) (R : Frames) :=
  ∀ a : Pair, Inside D t a.1 →
    let n := transformed p R a
    let v := axes t a
    (R a).det = 1 ∧ 0 < R a 0 0 ∧
    (∀ x y, lorentz ((R a).mulVec x) ((R a).mulVec y) = lorentz x y) ∧
    (∀ i : Fin 2, n (v i.castSucc.castSucc) 1 = 0 ∧ n (v i.castSucc.castSucc) 2 = 0) ∧
    0 < n (v 0) 3 ∧ n (v 1) 3 < 0 ∧ n (v 0) 0 = n (v 1) 0

def turn (u v : V4) : ℝ :=
  let c := (u 1*v 1 + u 2*v 2) /
    Real.sqrt ((u 1^2 + u 2^2)*(v 1^2 + v 2^2))
  if u 1*v 2 - u 2*v 1 < 0 then -Real.arccos c else Real.arccos c

def traceAngle (n : V → V4) (l : List V) : ℝ :=
  ((l.zip l.tail).map fun e => turn (n e.1) (n e.2)).sum

end CFMP7.Ball
