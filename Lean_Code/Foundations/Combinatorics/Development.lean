import Lean_Code.Foundations.Combinatorics.LiftData
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! R1 §6. A concrete development by words in marked face crossings. The
relations close all edge cycles without imposing relations between arbitrary
occurrences of a block. All sheets are kept; this is a combinatorial
construction, without claiming the topological or simply connected realization. -/
noncomputable section
namespace CFMP7.Combinatorics.Development
open Flags Links

variable {T : Type} (P : Pairing T)

/-- A forward step exits through the opposite flag of the *same* local edge. -/
def word (z : Flag T) : ℕ → FreeGroup (Face T)
  | 0 => 1
  | i+1 => word z i * FreeGroup.of (B (walk B (G P) z i)).1

def relations : Set (FreeGroup (Face T)) :=
  Set.range (fun f => FreeGroup.of f * FreeGroup.of (P.mate f)) ∪
  Set.range (fun z => word P z (period P z))

abbrev GroupOf := FreeGroup (Face T) ⧸ Subgroup.normalClosure (relations P)
def image : FreeGroup (Face T) →* GroupOf P := QuotientGroup.mk' _

theorem trivial_rel {x : FreeGroup (Face T)} (hx : x ∈ relations P) : image P x = 1 :=
  QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.subset_normalClosure hx)
abbrev Blocks := T × GroupOf P

def gen (f : Face T) : GroupOf P := image P (FreeGroup.of f)

theorem inverse (f : Face T) : gen P f * gen P (P.mate f) = 1 := by
  have h : FreeGroup.of f * FreeGroup.of (P.mate f) ∈ relations P := .inl ⟨f,rfl⟩
  simpa only [gen,map_mul] using trivial_rel P h

theorem cycle (z : Flag T) :
    image P (word P z (period P z)) = 1 :=
  trivial_rel P (.inr ⟨z,rfl⟩)

def face (f : Face (Blocks P)) : Face T := (f.1.1,f.2)
def across (f : Face (Blocks P)) : Face (Blocks P) :=
  (((P.mate (face P f)).1,f.1.2 * gen P (face P f)),(P.mate (face P f)).2)

theorem face_across (f : Face (Blocks P)) : face P (across P f) = P.mate (face P f) := rfl

def pairing : Pairing (Blocks P) where
  mate := across P
  twice f := by
    change (((P.mate (face P (across P f))).1,(across P f).1.2 *
      gen P (face P (across P f))),(P.mate (face P (across P f))).2) = f
    rw [face_across, P.twice]
    simp [across,mul_assoc,inverse,face]
  different f h := P.different (face P f) (congrArg (face P) h)
  perm f := P.perm (face P f)
  inverse f := P.inverse (face P f)
  reverses f := P.reverses (face P f)

def projection : Marking (pairing P) P where
  label := Prod.fst
  mate _ := rfl
  perm _ := rfl

def translate (g : GroupOf P) : Marking (pairing P) (pairing P) where
  label b := (b.1,g*b.2)
  mate f := Prod.ext (Prod.ext rfl (mul_assoc g f.1.2 (gen P (face P f))).symm) rfl
  perm _ := rfl

theorem transitive (u v : Blocks P) (h : u.1 = v.1) :
    ∃ g, (translate P g).label u = v := by
  exact ⟨v.2 * u.2⁻¹, Prod.ext h (inv_mul_cancel_right v.2 u.2)⟩

theorem onto : Function.Surjective (projection P).label := fun t => ⟨(t,1),rfl⟩

theorem fiber_walk (z : Flag (Blocks P)) (n : ℕ) :
    (walk B (G (pairing P)) z n).1.1.2 = z.1.1.2 *
      image P (word P ((projection P).flag z) n) := by
  induction n with
  | zero => simp [word,walk]
  | succ n ih =>
    rw [word,map_mul,← mul_assoc,← ih,← (projection P).flag_walk]
    rfl

variable [Fintype T]

theorem unbranched : (projection P).Unbranched := by
  classical
  intro z
  rw [degree_eq_period P _ (edge_connected P)]
  have he := ((projection P).flag_walk z _).trans (period_walk P ((projection P).flag z))
  refine Prod.ext (Prod.ext (Prod.ext (congrArg (fun h : Flag T => h.1.1) he) ?_)
    (congrArg (fun h : Flag T => h.1.2) he)) (congrArg (fun h : Flag T => h.2) he)
  rw [fiber_walk,cycle,mul_one]

theorem unique_flag {e : Edge (pairing P)} (z : Flag T)
    (hz : edge P z = (projection P).projEdge e) :
    ∃! k, edge (pairing P) k = e ∧ (projection P).flag k = z :=
  (projection P).unique_flag (unbranched P) z hz

theorem countable_group : Countable (GroupOf P) := by
  haveI : Countable (FreeGroup (Face T)) := by
    unfold FreeGroup
    infer_instance
  exact (QuotientGroup.mk_surjective (s := Subgroup.normalClosure (relations P))).countable

theorem countable_edges : Countable (Edge (pairing P)) := by
  haveI := countable_group P
  exact Marking.countable_edges _

variable {A : Realization.Pairing T}

def lifts (r : Relabel A (Glue.pairing P)) :
    Assembly.Lifts A (Blocks P) (Edge (pairing P)) (GroupOf P) :=
  (projection P).lifts r (translate P) (onto P) (fun _ _ => rfl) (transitive P)

/-- The oriented and unoriented labels coincide after relabelling, including
the order of occurrence along each edge. -/
theorem ring_closed (r : Relabel A (Glue.pairing P)) (e : Edge (pairing P)) :
    Marking.upper e ((lifts P r).deg e) = Marking.start e :=
  (projection P).upper_closed r (unbranched P) e




theorem from_input (o : Spec.Orientable A) :
    ∃ (Q : Pairing T) (r : Relabel A (Glue.pairing Q)),
      Countable (Edge (pairing Q)) ∧ (projection Q).Unbranched ∧
      ∀ e, Marking.upper e ((lifts Q r).deg e) = Marking.start e := by
  obtain ⟨Q,σ,h⟩ := o
  exact ⟨Q,⟨σ,h⟩,countable_edges Q,unbranched Q,ring_closed Q _⟩

end CFMP7.Combinatorics.Development
