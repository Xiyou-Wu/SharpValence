import Lean_Code.Foundations.Flow.SingleStepShared
import Lean_Code.Foundations.Flow.SuccessorReads

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {core : Set V} {src dst mid : V} {size nextSize : ℕ}

def endpoint (pair : V × V) (rev : Bool) := if rev then pair.2 else pair.1

def Agrees (D : Ball.Complex V) (pairs : Fin size → V × V) (src dst : V) : Option (Fin size) → Prop
  | none => rim D src dst
  | some idx => ∃ rev, src = endpoint (pairs idx) rev ∧ dst = endpoint (pairs idx) (!rev)

inductive Line (D : Ball.Complex V) (pairs : Fin size → V × V) :
    V → V → List V → List (Option (Fin size)) → Prop
  | one {src dst idx} (ok : Agrees D pairs src dst idx) : Line D pairs src dst [] [idx]
  | cons {src mid dst idx tail ids} (ok : Agrees D pairs src mid idx)
      (rest : Line D pairs mid dst tail ids) : Line D pairs src dst (mid::tail) (idx::ids)

variable {pairs : Fin size → V × V} {after : Fin nextSize → V × V}

theorem Line.append {xs ys ids labels} (first : Line D pairs src mid xs ids)
    (second : Line D pairs mid dst ys labels) : Line D pairs src dst (xs ++ mid::ys) (ids ++ labels) := by
  induction first with
  | one ok => exact .cons ok second
  | cons ok _ ih => exact .cons ok (ih second)

theorem reverse_rim (hr : rim D src dst) : rim D dst src := by
  obtain ⟨point,hp⟩ := hr
  refine ⟨point,?_⟩
  simp only [outer,face,contains,and_assoc,and_comm,and_left_comm,ne_comm] at hp ⊢
  exact hp

theorem Agrees.rev {idx} (hr : Agrees D pairs src dst idx) : Agrees D pairs dst src idx := by
  cases idx with
  | none => exact reverse_rim hr
  | some idx =>
    obtain ⟨rev,hs,hd⟩ := hr
    exact ⟨!rev,hd,by simpa using hs⟩

theorem Line.along {batch : Batch V} {plan : Schedule batch} {pairs : Fin plan.n → V × V}
    (act : ∀ idx, inner D (pairs idx).1 (pairs idx).2)
    (port : ∀ idx slot, face D (pairs idx).1 (pairs idx).2 (plan.dst idx slot))
    {tail : List V} {ids : Fin (tail.length+1) → Option (Fin plan.n)}
    (line : Line D pairs src dst tail (List.ofFn ids)) : plan.Along D dst src tail ids := by
  apply Schedule.Successors.Chain.along
  generalize List.ofFn ids = word at line ⊢
  have single {start stop idx} (agree : Agrees D pairs start stop idx) :
      Schedule.Successors.Good D plan.dst start stop idx := by
    cases idx with
    | none => exact agree
    | some idx =>
      obtain ⟨rev,rfl,rfl⟩ := agree
      cases rev
      · exact ⟨act idx,port idx⟩
      exact ⟨inner_swap (act idx),fun slot => swap (port idx slot)⟩
  clear ids
  induction line with
  | one agree => exact .one (single agree)
  | cons agree _ ih => exact .cons (single agree) ih

variable {endsAt : Fin size → Fin 4 → V} {labelFor : Fin size → Fin 4 → Bool → Option (Fin nextSize)}

def marksFor (labelFor : Fin size → Fin 4 → Bool → Option (Fin nextSize))
    (idx : Option (Fin size)) (rev : Bool) (slot : Fin 4) :=
  match idx with
  | none => [none]
  | some key => [labelFor key slot rev,labelFor key slot (!rev)]

def placed (rows : Fin size → Row) (endsAt : Fin size → Fin 4 → V) (idx : Option (Fin size)) : Gap V :=
  match idx with | none => .frozen | some key => .split (rows key) (endsAt key)

theorem Agrees.inserted (leg : ∀ idx slot rev, Agrees D after (endpoint (pairs idx) rev)
      (endsAt idx slot) (labelFor idx slot rev)) {idx} (agree : Agrees D pairs src dst idx)
    (rows : Fin size → Row) : ∃ rev, ∀ slot,
    Line D after src dst ((placed rows endsAt idx).insert slot) (marksFor labelFor idx rev slot) := by
  cases idx with
  | none => exact ⟨false,fun _ => .one agree⟩
  | some idx =>
    obtain ⟨rev,rfl,rfl⟩ := agree
    exact ⟨rev,fun slot => .cons (leg idx slot rev) (.one (leg idx slot (!rev)).rev)⟩

theorem Line.expand (leg : ∀ idx slot rev, Agrees D after (endpoint (pairs idx) rev)
      (endsAt idx slot) (labelFor idx slot rev)) (rows : Fin size → Row)
    {tail : List V} {ids : Fin (tail.length+1) → Option (Fin size)}
    (line : Line D pairs src dst tail (List.ofFn ids)) :
    ∃ rev : Fin (tail.length+1) → Bool, ∀ slots : Fin (tail.length+1) → Fin 4,
      Line D after src dst (insertAtGaps tail fun pos =>
        ((placed rows endsAt (ids pos)).insert (slots pos)))
        (List.ofFn (fun pos => marksFor labelFor (ids pos) (rev pos) (slots pos))).flatten := by
  induction tail generalizing src with
  | nil =>
    rw [List.ofFn_succ,List.ofFn_zero] at line
    cases line with
    | one agree =>
      obtain ⟨rev,hr⟩ := agree.inserted leg rows
      exact ⟨fun _ => rev,fun slots => by simpa [insertAtGaps,List.ofFn_succ] using hr (slots 0)⟩
  | cons point tail ih =>
    rw [List.ofFn_succ] at line
    cases line with
    | cons agree rest =>
      obtain ⟨rev,hr⟩ := agree.inserted leg rows
      obtain ⟨more,hm⟩ := ih rest
      refine ⟨Fin.cons rev more,fun slots => ?_⟩
      rw [List.ofFn_succ,List.flatten_cons,insertAtGaps]
      simpa only [Fin.cons_zero,Fin.cons_succ] using (hr (slots 0)).append (hm (fun pos => slots pos.succ))

end
end CFMP7.Flow.Wave
