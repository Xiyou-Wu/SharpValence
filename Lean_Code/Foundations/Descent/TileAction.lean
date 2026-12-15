import Lean_Code.Foundations.Geometry.DevelopLabels

namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component
open Realization (Idx)
open scoped Classical
noncomputable section

variable {T : Type} {P : Realization.Pairing T} {Q : Pairing T} {b : T}

def reverseMove (a : Move Q) : Move Q := ⟨a.v,a.u,a.eq.symm⟩

theorem moved_back (a : Move Q) (u : Sheet Q) :
    moved Q (reverseMove a) (moved Q a u) = u := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change factor Q (reverseMove a) (moved Q a u) * (factor Q a u * u.val.2) = u.val.2
  unfold factor
  change (if Gallery.anchor Q a.v.val.1 = Gallery.anchor Q u.val.1 then
    a.u.val.2 * a.v.val.2⁻¹ else 1) * _ = _
  rw [← a.eq]
  split <;> simp [mul_assoc]

def permMembers (a : Move Q) (b : T) : Equiv.Perm (Members Q b) where
  toFun j := ⟨moved Q a j.val,j.property⟩
  invFun j := ⟨moved Q (reverseMove a) j.val,j.property⟩
  left_inv j := Subtype.ext (moved_back a j.val)
  right_inv j := Subtype.ext (moved_back (reverseMove a) j.val)

def moveVertex (a : Move Q) : Vertex (restricted Q) → Vertex (restricted Q) :=
  Quot.map (Prod.map (moved Q a) id) (by
    intro x y he
    cases he with
    | face f i ne =>
      let g := Prod.map (moved Q a) id f
      have hm : moved Q a ((restricted Q).mate f).1 = ((restricted Q).mate g).1 :=
        congrArg Prod.fst ((act Q a).mate f)
      change AtFace (restricted Q) (g.1,i)
        (moved Q a ((restricted Q).mate f).1,Glue.transport (restricted Q) g i)
      rw [hm]
      exact AtFace.face g i ne)

theorem vertex_back (a : Move Q) (v : Vertex (restricted Q)) :
    moveVertex (reverseMove a) (moveVertex a v) = v := by
  induction v using Quot.inductionOn with
  | _ x =>
    change vertexOf _ (moved Q (reverseMove a) (moved Q a x.1)) x.2 = _
    rw [moved_back];rfl

def permVertex (a : Move Q) : Equiv.Perm (Vertex (restricted Q)) :=
  ⟨moveVertex a,moveVertex (reverseMove a),vertex_back a,vertex_back (reverseMove a)⟩

def moveLabel (r : Relabel P (Glue.pairing Q)) (a : Move Q) (x : ↥(Labels r b)) :
    ↥(Labels r b) :=
  ⟨moveVertex a x.val,by
    obtain ⟨j,i,rfl⟩ := label_onto x
    exact ⟨(permMembers a b j,i),rfl⟩⟩

def permLabels (r : Relabel P (Glue.pairing Q)) (a : Move Q) (b : T) :
    Equiv.Perm ↥(Labels r b) where
  toFun := moveLabel r a
  invFun := moveLabel r (reverseMove a)
  left_inv x := Subtype.ext (vertex_back a x.val)
  right_inv x := Subtype.ext (vertex_back (reverseMove a) x.val)

theorem label_perm (r : Relabel P (Glue.pairing Q)) (a : Move Q)
    (j : Members Q b) (i : Idx) :
    label r (permMembers a b j) i = permLabels r a b (label r j i) := rfl

theorem slot_perm (r : Relabel P (Glue.pairing Q)) (a : Move Q)
    (j : Members Q b) (i : Fin 6) :
    (Component.mark Q).slot r (permMembers a b j).val i =
      (act Q a).projEdge ((Component.mark Q).slot r j.val i) := rfl

theorem slot_exists (r : Relabel P (Glue.pairing Q)) (e : E Q) :
    ∃ (j : Members Q (component e)) (s t : Idx), s ≠ t ∧
      (Component.mark Q).slot r j.val (Glue.index s t) = e := by
  let z := Marking.start e
  let i := (r.symm.slot (position ((Component.mark Q).flag z))).2
  have pick : ∀ i : Fin 6, ∃ s t : Idx, s ≠ t ∧ Glue.index s t = i := by decide
  obtain ⟨s,t,ne,he⟩ := pick i
  refine ⟨⟨z.1.1,rfl⟩,s,t,ne,?_⟩
  rw [he]
  exact ((Component.mark Q).slot_pos r z).trans (Marking.start_edge e)

end
end CFMP7.Combinatorics.Growing
