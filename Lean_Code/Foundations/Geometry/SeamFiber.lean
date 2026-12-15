import Lean_Code.Foundations.Shared.Spec

namespace CFMP7.Realization
open Spec
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
  (c : Compatible P G)

private theorem piece_heq {s t : T} (h : s = t) {x : Piece (G s)} {y : Piece (G t)}
    (he : x.val = y.val) : HEq x y := by
  subst t
  exact heq_of_eq (Subtype.ext he)

theorem seam_reverse {u v : Pieces G} (h : Seam c u v) : Seam c v u := by
  cases h with
  | face t i x =>
    let s := P.mate t i
    let j := P.label t i i
    let y := (c t i).faceEquiv x
    have e : sidePoint (G := G) (P.mate s j) (P.label s j j) ((c s j).faceEquiv y) =
        sidePoint t i x := by
      have ht : P.mate s j = t := P.reverse t i
      have he : move (P.label s j) y.val = x.val := by
        rw [show P.label s j = _ from P.invLabel t i]
        change move _ (move _ x.val) = _
        funext k
        simp [move]
      apply Sigma.ext ht
      exact piece_heq ht he
    rw [← e]
    exact .face s j y

theorem seam_property (Q : Pieces G → Prop)
    (h : ∀ a b, Seam c a b → Q a → Q b) {u v : Pieces G}
    (e : Quot.mk (Seam c) u = Quot.mk (Seam c) v) (hu : Q u) : Q v := by
  let f : Glued c → Prop :=
    Quot.lift Q fun a b hab => propext ⟨h a b hab,h b a (seam_reverse c hab)⟩
  have H := congrArg f e
  exact H.mp hu

theorem point_boundary (t : T) (x : Piece (G t)) :
    point c t x ∈ boundary c ↔ ∃ k, row (G t) x.val k = 0 := by
  constructor
  · rintro ⟨s,y,k,hk,e⟩
    refine seam_property c (fun u => ∃ j, row (G u.1) u.2.val j = 0) ?_ e ⟨k,hk⟩
    intro a b hab
    cases hab with
    | face u i w =>
      rintro ⟨j,hj⟩
      change row (G u) w.val j = 0 at hj
      have ne : j ≠ i := by
        intro he
        subst j
        linarith [w.property.1.strictRow i,w.property.2]
      exact ⟨P.label u i j, ((c u i).row_move w.property.2 ne).trans hj⟩
  · rintro ⟨k,hk⟩
    exact ⟨t,x,k,hk,rfl⟩



def regular (x : Pieces G) : Prop :=
  ∀ i j, x.2.val i = 0 → x.2.val j = 0 → i = j

theorem regular_across {x y : Pieces G} (h : Seam c x y) (hx : regular x) : regular y := by
  cases h with
  | face t i x =>
    intro j k
    obtain ⟨a,rfl⟩ := (P.label t i).surjective j
    obtain ⟨b,rfl⟩ := (P.label t i).surjective k
    change move (P.label t i) x.val _ = 0 → move (P.label t i) x.val _ = 0 → _
    rw [move_at,move_at]
    exact fun ha hb => congrArg _ (hx a b ha hb)

theorem seam_unique {x y z : Pieces G} (hx : regular x) (h : Seam c x y)
    (g : Seam c x z) : y = z := by
  generalize he : x = w at g
  cases h with
  | face t i x =>
    cases g with
    | face u j v =>
      have hu : t = u := congrArg Sigma.fst he
      subst u
      have hv : x.val = v.val := congrArg (fun p : Pieces G => p.2.val) he
      have hi := hx i j x.property.2 (hv ▸ v.property.2)
      subst j
      rw [show v = x from Subtype.ext hv.symm]

theorem regular_fiber {x y : Pieces G} (hx : regular x) :
    Quot.mk (Seam c) x = Quot.mk (Seam c) y ↔ x = y ∨ Seam c x y := by
  constructor
  · intro e
    refine seam_property c (fun u => x = u ∨ Seam c x u) ?_ e (.inl rfl)
    rintro a b h (rfl|ha)
    · exact .inr h
    · exact .inl (seam_unique c (regular_across c ha hx) (seam_reverse c ha) h)
  · rintro (rfl|h)
    · rfl
    · exact Quot.sound h

end CFMP7.Realization
