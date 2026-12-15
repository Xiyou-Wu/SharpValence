import Lean_Code.Proofs.Local.Chamber
import Lean_Code.Interfaces.LiftPiece

/-! The canonical set of all lifts carries the prescribed pairing, even
when a tetrahedron is incident to itself. Gluing is by actual equality
on the entire closed face. -/
noncomputable section
namespace CFMPA.Kojima.Chamber
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {T I : Type} {P : Pairing T} {A : T → Realization.Gram} {n : I → V4}
  {c : Compatible P A} {d : MetricSpace (Glued c)} {p : wallRegion n → Glued c}
  (h : Chamber c d n p)

include h in
theorem live [Nonempty T] : Nonempty (BlockLift c p) := by
  let t := Classical.arbitrary T
  obtain ⟨y,hy⟩ := h.onto (point c t (center _))
  obtain ⟨f,cf,pf,_⟩ := lift_piece h.cover t (center _) y hy
  exact ⟨t,f,cf,pf⟩

include h in
theorem equal (a b : BlockLift c p) (x : Piece (A a.base)) (y : Piece (A b.base))
    (e : (⟨a.base,x⟩ : Pieces A) = ⟨b.base,y⟩) (eq : a.f x = b.f y) : a = b := by
  rcases a with ⟨t,f,cf,pf⟩
  rcases b with ⟨s,g,cg,pg⟩
  change (⟨t,x⟩ : Pieces A) = ⟨s,y⟩ at e
  cases e
  obtain rfl := lift_piece_unique h.cover _ _ cf cg pf pg eq
  rfl

abbrev here {G : Realization.Gram} {i : Idx} (x : Face G i) : Piece G :=
  ⟨x.val,x.property.1⟩

theorem here_cont (G : Realization.Gram) (i : Idx) :
    Continuous (here : Face G i → Piece G) :=
  continuous_subtype_val.subtype_mk _

theorem there_cont {G B : Realization.Gram} {i : Idx} {σ : Equiv.Perm Idx}
    (m : Matches G B i σ) :
    Continuous (fun x : Face G i => here (m.faceEquiv x)) := by
  have hc : Continuous (fun x : Face G i => move σ x.val) :=
    continuous_pi fun l => (continuous_apply _).comp continuous_subtype_val
  exact hc.subtype_mk _

include h in
theorem neighbor (a : BlockLift c p) (i : Idx) :
    ∃ f : Piece (A (P.mate a.base i)) → wallRegion n, Continuous f ∧
      (∀ z, p (f z) = point c (P.mate a.base i) z) ∧
      (∀ x : Face (A a.base) i, a.f (here x) = f (here ((c a.base i).faceEquiv x))) := by
  obtain ⟨x,_⟩ := face_injective (A a.base) i
  obtain ⟨f,cf,pf,ef⟩ := lift_piece h.cover (P.mate a.base i) (here ((c a.base i).faceEquiv x))
    (a.f (here x)) ((a.proj _).trans (glued_pair c a.base i x))
  letI := pc_face (A a.base) i
  refine ⟨f,cf,pf,?_⟩
  exact congrFun (h.cover.eq_of_comp_eq (a.cont.comp (here_cont _ i))
    (cf.comp (there_cont (c a.base i)))
    (funext fun z => (a.proj _).trans ((glued_pair c a.base i z).trans (pf _).symm)) x ef.symm)

def next (a : BlockLift c p) (i : Idx) : BlockLift c p :=
  ⟨P.mate a.base i,(h.neighbor a i).choose,(h.neighbor a i).choose_spec.1,
    (h.neighbor a i).choose_spec.2.1⟩

theorem glue (a : BlockLift c p) (i : Idx) (x : Face (A a.base) i) :
    a.f (here x) = (h.next a i).f (here ((c a.base i).faceEquiv x)) :=
  (h.neighbor a i).choose_spec.2.2 x

theorem pair_eq {t s : T} (e : t = s) {x : Piece (A t)} {y : Piece (A s)}
    (ev : x.val = y.val) : (⟨t,x⟩ : Pieces A) = ⟨s,y⟩ := by
  subst s
  rw [show x = y from Subtype.ext ev]

theorem reverse (a : BlockLift c p) (i : Idx) :
    h.next (h.next a i) (P.label a.base i i) = a := by
  obtain ⟨x,_⟩ := face_injective (A a.base) i
  have e := (h.glue a i x).trans
    (h.glue (h.next a i) (P.label a.base i i) ((c a.base i).faceEquiv x))
  apply h.equal _ _ _ _ _ e.symm
  apply pair_eq (P.reverse a.base i)
  change move (P.label (P.mate a.base i) (P.label a.base i i))
    (move (P.label a.base i) x.val) = x.val
  rw [P.invLabel]
  ext l
  simp [move]

def lifted : Pairing (BlockLift c p) where
  mate := h.next
  label a i := P.label a.base i
  reverse := h.reverse
  invLabel a i := P.invLabel a.base i
  free a i := (P.free a.base i).imp
    (fun ne eq => ne (congrArg BlockLift.base eq)) id

end CFMPA.Kojima.Chamber
