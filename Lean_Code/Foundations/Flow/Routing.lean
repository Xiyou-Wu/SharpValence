import Lean_Code.Foundations.Shared.Paths
import Lean_Code.Foundations.Flow.Transport

/-! R1 283–297. Construct indexed, positively weighted instances of
    Ball.Valid from finite sequences of admissible gap refinements.
    The terminal branch numbering is a reindexing of positive support. -/
namespace CFMP7.Flow
open CFMP7.Ball CFMP7.Annulus
noncomputable section

variable {V : Type} [DecidableEq V] {D : Complex V} {v : Tet V} {f : Split V}

inductive Allowed (D : Complex V) (v : Tet V) (f : Split V) (u w : V) : List V → Prop
  | keep : Allowed D v f u w []
  | via {z : V} (hu : inner D u w) (ht : face D u w z)
      (hm : z ∉ Set.range v) (ho : z ∉ old f) : Allowed D v f u w [z]

def Legal (D : Complex V) (v : Tet V) (f : Split V) (w : V) :
    (u : V) → (p : List V) → (Fin (p.length + 1) → List V) → Prop
  | u, [], g => Allowed D v f u w (g 0)
  | u, x::xs, g => Allowed D v f u x (g 0) ∧ Legal D v f w x xs (fun j => g j.succ)

theorem prepend {l start p r : List V} {u w : V}
    (h : Refines D v f start (l ++ u :: w :: r)) (hp : Allowed D v f u w p) :
    Refines D v f start ((l ++ u :: p) ++ w :: r) := by
  cases hp with
  | keep => simpa
  | via hi ht hm ho => simpa using Refines.step h hi ht hm ho

theorem expand_route {l start : List V} {u w : V} {p : List V} {g : Fin (p.length+1) → List V}
    (h : Refines D v f start (l ++ u :: (p ++ [w]))) (hp : Legal D v f w u p g) :
    Refines D v f start (l ++ u :: (insertAtGaps p g ++ [w])) := by
  induction p generalizing u l with
  | nil =>
    rw [Legal] at hp
    simpa [insertAtGaps] using prepend (r := []) h hp
  | cons x xs ih =>
    rw [Legal] at hp
    have hu := prepend (w := x) (r := xs ++ [w]) h hp.1
    simpa [insertAtGaps] using ih hu hp.2

theorem change_seed {f' : Split V} {start p : List V}
    (h : Refines D v f start p) (he : old f = old f') :
    Refines D v f' start p := by
  induction h with
  | refl => exact .refl
  | step _ hi ht hm ho ih => exact .step ih hi ht hm (by rw [← he]; exact ho)

structure Batch (V : Type) where
  Path : Type
  finite : Fintype Path
  tag : Path → Tag
  mid : Path → List V
  w : Path → ℝ

attribute [instance] Batch.finite

def first (D : Complex V) (v : Tet V) (f : Split V) : Batch V :=
  ⟨Tag, inferInstance, id, seed f, base (active D v)⟩

def expand (B : Batch V) (plan : Plan B.mid) : Batch V :=
  ⟨Child B.mid, inferInstance, fun c => B.tag c.1, newMid B.mid plan, newWeight B.mid plan B.w⟩

def Admissible (D : Complex V) (v : Tet V) (f : Split V) (B : Batch V)
    (plan : Plan B.mid) : Prop :=
  ∀ c : Child B.mid, 0 < newWeight B.mid plan B.w c →
    let a := Ball.ends v (B.tag c.1)
    Legal D v f a.2 a.1 (B.mid c.1) (fun j => (plan c.1 j).insert (c.2 j))

inductive Process (D : Complex V) (v : Tet V) (f : Split V) : Batch V → Prop
  | init : Process D v f (first D v f)
  | step {B : Batch V} (prior : Process D v f B) (plan : Plan B.mid)
      (ok : Admissible D v f B plan) : Process D v f (expand B plan)

variable {B : Batch V}

theorem Process.nonneg (proc : Process D v f B) : ∀ p, 0 ≤ B.w p := by
  induction proc with
  | init =>
    change ∀ t : Tag, 0 ≤ Annulus.base (active D v) t
    rintro (i | (i | i)) <;> simp [Annulus.base] <;> norm_num <;> split <;> norm_num
  | step _ plan _ ih => exact weight_nonneg _ plan _ ih

theorem Process.mass (proc : Process D v f B) (t : Tag) :
    (∑ p, if B.tag p = t then B.w p else 0) = base (active D v) t := by
  induction proc with
  | init => simp [first]
  | @step B _ plan _ ih => exact (preserve_tag _ plan B.w B.tag t).trans ih

theorem Process.built (proc : Process D v f B) :
    ∀ p, 0 < B.w p → Refines D v f (route v (B.tag p) (seed f (B.tag p)))
      (route v (B.tag p) (B.mid p)) := by
  induction proc with
  | init => exact fun _ _ => .refl
  | @step B oldproc plan ok ih =>
    intro c h
    change 0 < newWeight B.mid plan B.w c at h
    have h' : 0 < B.w c.1 := by
      rcases (oldproc.nonneg c.1).eq_or_lt with he|ht
      · simp [newWeight, branchMass, ← he] at h
      · exact ht
    exact expand_route (l := []) (ih c.1 h') (ok c h)

end
end CFMP7.Flow
