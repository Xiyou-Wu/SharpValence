import Lean_Code.Foundations.Combinatorics.Development

/-! R1 §6. Select exactly one face-connected development over each
component. Translation can be restricted to that component alone. -/
noncomputable section
namespace CFMP7.Combinatorics
open Flags

variable {T U : Type} {P : Pairing T} {Q : Pairing U}

/-- A finite gallery of crossed faces. Self-pairings give ordinary steps. -/
inductive Gallery (P : Pairing T) (a : T) : T → Prop
  | start : Gallery P a a
  | step {b : T} (h : Gallery P a b) (i : Fin 4) : Gallery P a (P.mate (b,i)).1

namespace Gallery

theorem trans {a b c : T} (h : Gallery P a b) (k : Gallery P b c) : Gallery P a c := by
  induction k with
  | start => exact h
  | step _ i ih => exact ih.step i

theorem symm {a b : T} (h : Gallery P a b) : Gallery P b a := by
  induction h with
  | start => exact .start
  | @step b _ i ih =>
    refine Gallery.trans (b := b) ?_ ih
    simpa only [Prod.mk.eta,P.twice (b,i)] using
      (Gallery.step (P := P) (a := (P.mate (b,i)).1) .start (P.mate (b,i)).2)

theorem map (m : Marking Q P) {a b : U} (h : Gallery Q a b) :
    Gallery P (m.label a) (m.label b) := by
  induction h with
  | start => exact .start
  | @step b _ i ih =>
    have e : m.label (Q.mate (b,i)).1 = (P.mate (m.label b,i)).1 :=
      congrArg Prod.fst (m.mate (b,i))
    rw [e]
    exact ih.step i

theorem lift (m : Marking Q P) {u : U} {b : T} (h : Gallery P (m.label u) b) :
    ∃ v, Gallery Q u v ∧ m.label v = b := by
  induction h with
  | start => exact ⟨u,.start,rfl⟩
  | step _ i ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    exact ⟨_,hv.step i,congrArg Prod.fst (m.mate (v,i))⟩

def rel (P : Pairing T) : Setoid T where
  r := Gallery P
  iseqv := ⟨fun _ => .start,Gallery.symm,Gallery.trans⟩

def anchor (P : Pairing T) (a : T) : T := (Quotient.mk (rel P) a).out

theorem anchored (P : Pairing T) (a : T) : Gallery P (anchor P a) a :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (rel P) a))

theorem same {a b : T} (h : Gallery P a b) : anchor P a = anchor P b :=
  congrArg Quotient.out (Quotient.sound (s := rel P) h)

theorem across (P : Pairing T) (a : T) (i : Fin 4) :
    anchor P (P.mate (a,i)).1 = anchor P a :=
  (same (Gallery.step .start i)).symm

end Gallery

namespace Component
open Development Gallery
open scoped Classical

variable (P : Pairing T)

def selected (u : Blocks P) : Prop := Gallery (pairing P) (anchor P u.1,1) u
abbrev Sheet := {u : Blocks P // selected P u}

theorem stable {u v : Blocks P} (hu : selected P u) (h : Gallery (pairing P) u v) :
    selected P v := by
  have he : anchor P u.1 = anchor P v.1 := (h.map (projection P)).same
  unfold selected
  rw [← he]
  exact Gallery.trans hu h

theorem common {u v : Sheet P} (h : Gallery P u.val.1 v.val.1) :
    Gallery (pairing P) u.val v.val := by
  have hv := v.property
  unfold selected at hv
  rw [← h.same] at hv
  exact Gallery.trans (Gallery.symm u.property) hv

def baseFace (f : Face (Sheet P)) : Face (Blocks P) := (f.1.val,f.2)

def cross (f : Face (Sheet P)) : Face (Sheet P) :=
  (⟨((pairing P).mate (baseFace P f)).1,
    stable P f.1.property (Gallery.step .start f.2)⟩,((pairing P).mate (baseFace P f)).2)

theorem base_cross (f : Face (Sheet P)) :
    baseFace P (cross P f) = (pairing P).mate (baseFace P f) := rfl

theorem base_inj : Function.Injective (baseFace P) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Face (Blocks P) => z.2) h)

def restricted : Pairing (Sheet P) where
  mate := cross P
  twice f := base_inj P (by rw [base_cross,base_cross,(pairing P).twice])
  different f eq := (pairing P).different (baseFace P f) (congrArg (baseFace P) eq)
  perm f := (pairing P).perm (baseFace P f)
  inverse f := (pairing P).inverse (baseFace P f)
  reverses f := (pairing P).reverses (baseFace P f)

def inclusion : Marking (restricted P) (pairing P) where
  label := Subtype.val
  mate _ := rfl
  perm _ := rfl

def mark : Marking (restricted P) P where
  label u := u.val.1
  mate _ := rfl
  perm _ := rfl

theorem onto : Function.Surjective (mark P).label := by
  intro t
  obtain ⟨v,hv,he⟩ := Gallery.lift (projection P) (u := (anchor P t,1)) (anchored P t)
  change v.1 = t at he
  exact ⟨⟨v,by unfold selected; rw [he]; exact hv⟩,he⟩

theorem connected_over {u v : Sheet P} (h : Gallery P u.val.1 v.val.1) :
    Gallery (restricted P) u v := by
  obtain ⟨w,hw,he⟩ := Gallery.lift (inclusion P) (u := u) (common P h)
  exact (show w = v from Subtype.ext he) ▸ hw

/-- Two blocks in a common fibre determine the translation on this
component. On every other component we take the identity. -/
structure Move where
  u : Sheet P
  v : Sheet P
  eq : u.val.1 = v.val.1

def factor (g : Move P) (u : Sheet P) : GroupOf P :=
  if anchor P g.u.val.1 = anchor P u.val.1 then g.v.val.2 * g.u.val.2⁻¹ else 1

def moved (g : Move P) (u : Sheet P) : Sheet P :=
  ⟨(translate P (factor P g u)).label u.val, by
    by_cases h : anchor P g.u.val.1 = anchor P u.val.1
    · have hgu := (anchored P g.u.val.1).symm
      rw [h] at hgu
      have hp := common P (u := g.u) (v := u) (hgu.trans (anchored P u.val.1))
      have he : (translate P (factor P g u)).label g.u.val = g.v.val := by
        exact Prod.ext g.eq (by
          change factor P g u * g.u.val.2 = g.v.val.2
          rw [factor,if_pos h,inv_mul_cancel_right])
      have h' := hp.map (translate P (factor P g u))
      rw [he] at h'
      exact stable P g.v.property h'
    · simpa only [translate,factor,if_neg h,one_mul,Prod.mk.eta] using u.property⟩

def act (g : Move P) : Marking (restricted P) (restricted P) where
  label := moved P g
  mate f := by
    have same : factor P g ((restricted P).mate f).1 = factor P g f.1 := by
      unfold factor
      change (if anchor P _ = anchor P (P.mate (f.1.val.1,f.2)).1 then _ else _) = _
      rw [Gallery.across]
    apply base_inj P
    change (((translate P (factor P g ((restricted P).mate f).1)).label
      ((restricted P).mate f).1.val),((restricted P).mate f).2) = _
    rw [same]
    exact (translate P (factor P g f.1)).mate (baseFace P f)
  perm _ := rfl

theorem transitive (u v : Sheet P) (h : (mark P).label u = (mark P).label v) :
    ∃ g, (act P g).label u = v := by
  let g : Move P := ⟨u,v,h⟩
  refine ⟨g,Subtype.ext (Prod.ext h ?_)⟩
  change factor P g u * u.val.2 = v.val.2
  rw [factor,if_pos rfl,inv_mul_cancel_right]

variable [Fintype T]

theorem unbranched : (mark P).Unbranched := by
  intro z
  have inj : Function.Injective (inclusion P).flag := fun _ _ eq =>
    Prod.ext (Prod.ext (Subtype.ext (congrArg (fun w : Flag (Blocks P) => w.1.1) eq))
      (congrArg (fun w : Flag (Blocks P) => w.1.2) eq)) (congrArg (fun w : Flag (Blocks P) => w.2) eq)
  apply inj
  rw [Marking.flag_walk]
  exact Development.unbranched P ((inclusion P).flag z)

theorem countable : Countable (Sheet P) := by
  haveI := countable_group P
  infer_instance

end Component
end CFMP7.Combinatorics


