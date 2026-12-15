import Lean_Code.Foundations.Shared.Ball
import Lean_Code.Foundations.Annulus.Projection
import Lean_Code.Foundations.Flow.Star

noncomputable section
namespace CFMP7.Ball
open Annulus
open scoped Classical
variable {V : Type} [DecidableEq V]

structure Split (V : Type) where
  x : Fin 5 → V
  y : Fin 5 → V
  n : ℕ
  tag : Fin n → Tag
  mid : Fin n → List V
  w : Fin n → ℝ

def waist (v : Tet V) (k : Fin 4) : V × V :=
  ![(v 0,v 2),(v 0,v 3),(v 1,v 2),(v 1,v 3)] k

def ends (v : Tet V) : Tag → V × V
  | .inl _ => (v 0,v 1)
  | .inr (.inl _) => (v 2,v 3)
  | .inr (.inr k) => waist v k

def seed (f : Split V) : Tag → List V
  | .inl j => [f.x j]
  | .inr (.inl j) => [f.y j]
  | .inr (.inr _) => []

def route (v : Tet V) (s : Tag) (m : List V) :=
  (ends v s).1 :: (m ++ [(ends v s).2])

def active (D : Complex V) (v : Tet V) (i : Fin 4) :=
  decide (inner D (waist v i).1 (waist v i).2)

def old (f : Split V) : Finset V :=
  Finset.univ.image f.x ∪ Finset.univ.image f.y

def inserted (f : Split V) : Finset V :=
  ((Finset.univ.filter fun k => 0 < f.w k).biUnion fun k => (f.mid k).toFinset) \ old f

def μ (f : Split V) := Flow.through f.mid f.w

/-- Only internal segments through actual triangles are replaced.
The old vertices of other branches cannot be used to reconnect the path. -/
inductive Refines (D : Complex V) (v : Tet V) (f : Split V) (start : List V) : List V → Prop
  | refl : Refines D v f start start
  | step {l r : List V} {u w z : V}
      (prev : Refines D v f start (l ++ u :: w :: r))
      (int : inner D u w) (tri : face D u w z)
      (fresh : z ∉ Set.range v) (off : z ∉ old f) :
      Refines D v f start (l ++ u :: z :: w :: r)

structure Valid (D : Complex V) (v : Tet V) (f : Split V) : Prop where
  distinct : (old f).card = 10
  free : ∀ i ∈ old f, i ∉ Set.range v
  sx : ∀ j, face D (v 0) (v 1) (f.x j)
  sy : ∀ j, face D (v 2) (v 3) (f.y j)
  pos : ∀ k, 0 < f.w k
  mass : ∀ s, (∑ k, if f.tag k = s then f.w k else 0) = base (active D v) s
  built : ∀ k, Refines D v f (route v (f.tag k) (seed f (f.tag k)))
    (route v (f.tag k) (f.mid k))
  frozen : ∀ k, (route v (f.tag k) (f.mid k)).IsChain (rim D)

def Paid (f : Split V) : Prop :=
  ∃ (b c : Fin 4 → Bool) (vs : List V), vs.Nodup ∧ vs.toFinset = inserted f ∧
    Flow.Trace (μ f) (Flow.doubleSeed b c) vs

theorem paid_budget {f : Split V} (h : Paid f) : Flow.Budget (inserted f) (μ f) := by
  obtain ⟨_,_,vs,hn,hv,tr⟩ := h
  rw [← hv]
  exact Flow.budget_of_trace tr hn

abbrev Branch (V : Type) := (f : Split V) × Fin f.n
def Final (D : Complex V) (t : Tet V) (i : Fin 3) (b : Bool) (γ : Branch V) :=
  Valid D (axes t (i,b)) γ.1 ∧ 0 < γ.1.w γ.2 ∧ ∃ j, γ.1.tag γ.2 = .inr (.inl j)

def L (t : Tet V) (p : V → V3) (R : Frames) (i : Fin 3) (b : Bool) (γ : Branch V) :=
  traceAngle (transformed p R (i,b))
    (route (axes t (i,b)) (γ.1.tag γ.2) (γ.1.mid γ.2))

end CFMP7.Ball
