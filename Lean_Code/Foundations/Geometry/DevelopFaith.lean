import Lean_Code.Foundations.Geometry.DevelopAdjacent

noncomputable section
namespace CFMP7.Combinatorics
open Flags Assembly Component Filter Winding.Relative
open Realization (Idx)
open scoped Classical Topology

variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}

namespace Window
variable {W : Window m r} {u w : U}

theorem face_vertex (hf : W.FullFaces)
    (hu : u ∈ W.seen) (hw : w ∈ W.seen) (ne : u ≠ w)
    {i : Idx} {y z : W.l.V}
    (h : Ball.oriented (W.block u) (W.v u i) y z)
    (h' : Ball.oriented (W.block w) y (W.v u i) z) :
    ∃ j, W.v w j = W.v u i ∧ vertexOf R u i = vertexOf R w j := by
  obtain ⟨σ,_,h0,h1,h2⟩ := h
  obtain ⟨ρ,_,g0,g1,g2⟩ := h'
  obtain ⟨k,hk⟩ := (show W.block u (σ 3) ∈ Set.range (W.v u) by
    rw [W.rangeEq hu]; exact ⟨_,rfl⟩)
  have he : i ≠ k := by
    intro e
    rw [e,hk] at h0
    exact (by decide : (0:Idx) ≠ 3) (σ.injective (W.l.ball.simple _ (W.mem _ hu) h0))
  have hm : (R.mate (u,k)).1 = w := by
    apply hf u hu w hw k ne
    intro j hj
    obtain ⟨a,ha⟩ := (show W.v u j ∈ Set.range (W.block u) by
      rw [← W.rangeEq hu]; exact ⟨_,rfl⟩)
    obtain ⟨a,rfl⟩ := σ.surjective a
    rw [W.rangeEq hw,← ha]
    fin_cases a
    · exact ⟨ρ 1,g1.trans h0.symm⟩
    · exact ⟨ρ 0,g0.trans h1.symm⟩
    · exact ⟨ρ 2,g2.trans h2.symm⟩
    · exact (hj (W.simple hu (ha.symm.trans hk.symm))).elim
  have hw' : (R.mate (u,k)).1 ∈ W.seen := hm.symm ▸ hw
  refine ⟨Glue.transport R (u,k) i,?_,?_⟩
  · rw [← hm]
    exact (W.across (u,k) hu hw' i he).symm
  · rw [← hm]
    exact Quot.sound (.face (u,k) i he)

theorem faithful (hf : W.FullFaces) (hs : Shellable W.l.ball)
    (hu : u ∈ W.seen) (hw : w ∈ W.seen) {i j : Idx} (he : W.v u i = W.v w j) :
    vertexOf R u i = vertexOf R w j := by
  letI := W.l.finite
  have h := star_paths hs W.l.ok.2.2.1 (W.v u i) (W.block u) (W.block w)
    (W.mem _ hu) (W.mem _ hw) (by rw [← W.rangeEq hu]; exact ⟨i,rfl⟩)
    (by rw [← W.rangeEq hw]; exact ⟨j,he.symm⟩)
  have H (t) (ht : Relation.ReflTransGen (Adj W.l.ball (W.v u i)) (W.block u) t) :
      ∃ v ∈ W.seen, W.block v = t ∧ ∃ k, W.v v k = W.v u i ∧ vertexOf R u i = vertexOf R v k := by
    induction ht with
    | refl => exact ⟨u,hu,rfl,i,rfl,rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨v,hv,rfl,k,hk,e⟩ := ih
      obtain ⟨w,hw,rfl⟩ := W.allBlocks _ hab.2.1
      by_cases ne : v = w
      · exact ⟨v,hv,by rw [ne],k,hk,e⟩
      obtain ⟨y,z,ht,ht'⟩ := hab.2.2
      rw [← hk] at ht ht'
      obtain ⟨l,hl,e'⟩ := face_vertex hf hv hw ne ht ht'
      exact ⟨w,hw,rfl,l,hl.trans hk,e.trans e'⟩
  obtain ⟨v,hv,hvw,k,hk,e⟩ := H _ h
  obtain rfl := W.unique hv hw hvw
  obtain rfl := W.simple hv (hk.trans he)
  exact e

end Window

namespace Growing
variable (g : Growing r) {b : T}

theorem eventual_vertex {u v : Sheet Q} {i j : Idx} (hu : idx u = b) (hv : idx v = b)
    (e : vertexOf (restricted Q) u i = vertexOf (restricted Q) v j) :
    ∀ᶠ n in atTop, (g.w n b).v u i = (g.w n b).v v j := by
  let D (z : Sheet Q × Idx) := idx z.1 = b →
    ∀ᶠ n in atTop, (g.w n b).v u i = (g.w n b).v z.1 z.2
  have H (z w) (h : AtFace (restricted Q) z w) : D z = D w := by
    cases h with
    | face f k ne =>
      have hh := idx_cross f
      unfold D
      dsimp only
      rw [hh]
      apply propext
      have ha (e : idx f.1 = b) :
          ∀ᶠ n in atTop, (g.w n b).v f.1 k =
            (g.w n b).v ((restricted Q).mate f).1 (Glue.transport (restricted Q) f k) := by
        filter_upwards [g.seen ⟨f.1,e⟩,g.seen ⟨_,hh.trans e⟩] with n hn hm
        exact (g.w n b).across f hn hm k ne
      exact ⟨fun h e => ((h e).and (ha e)).mono fun _ m => m.1.trans m.2,
        fun h e => ((h e).and (ha e)).mono fun _ m => m.1.trans m.2.symm⟩
  have h : D (u,i) = D (v,j) := congrArg (Quot.lift D H) e
  exact h.mp (fun _ => Eventually.of_forall fun _ => rfl) hv

def placed (g : Growing r) (n : ℕ) (j : Members Q b) (i : Idx) :=
  (g.w n b).v j.val (r.σ ((Component.mark Q).label j.val) i)

def representative (g : Growing r) (n : ℕ) (l : ↥(Labels r b)) : (g.w n b).l.V :=
  g.placed n l.property.choose.1 l.property.choose.2

theorem representative_eq (j : Members Q b) (i : Idx) :
    ∀ᶠ n in atTop, g.representative n (label r j i) = g.placed n j i :=
  g.eventual_vertex (label r j i).property.choose.1.property j.property
    (label r j i).property.choose_spec

theorem representative_ne
    (hf : ∀ n, (g.w n b).FullFaces) (hs : ∀ n, Shellable (g.w n b).l.ball)
    (l k : ↥(Labels r b)) (ne : l ≠ k) :
    ∀ᶠ n in atTop, g.representative n l ≠ g.representative n k := by
  filter_upwards [g.seen l.property.choose.1,g.seen k.property.choose.1] with n hl hk eq
  have e := Window.faithful (hf n) (hs n) hl hk eq
  exact ne (Subtype.ext (l.property.choose_spec.symm.trans (e.trans k.property.choose_spec)))

end Growing
end CFMP7.Combinatorics
