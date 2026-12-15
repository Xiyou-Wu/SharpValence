import Lean_Code.Foundations.Assembly.Canonical

/-! A finite marked subcomplex of an oriented development. Vertices are
read in the numbering of the oriented pairing. Actual blocks in the level
are ordered by the original numbering up to the transposition (0 1).
No length, angle or interior-edge data enter the definition. -/
noncomputable section
namespace CFMP7.Combinatorics
open Flags Assembly
open scoped Classical
variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}

structure Window (m : Marking R Q) (r : Relabel P (Glue.pairing Q)) where
  l : Level
  seen : Set U
  v : U → Ball.Tet l.V
  block : U → Ball.Tet l.V
  order : ∀ u ∈ seen, v u ∘ r.σ (m.label u) = block u ∨
    v u ∘ r.σ (m.label u) = block u ∘ Equiv.swap 0 1
  mem : ∀ u ∈ seen, block u ∈ l.ball.blocks
  allBlocks : ∀ t ∈ l.ball.blocks, ∃ u ∈ seen, block u = t
  unique : Set.InjOn block seen
  across : ∀ f : Face U, f.1 ∈ seen → (R.mate f).1 ∈ seen →
    ∀ i, i ≠ f.2 → v f.1 i = v (R.mate f).1 (Glue.transport R f i)
  sameEdge : ∀ u ∈ seen, ∀ w ∈ seen, ∀ i j k d : Fin 4, i ≠ j →
    v u i = v w k → v u j = v w d →
    Glue.lookup (edge R) u i j = Glue.lookup (edge R) w k d

namespace Window
variable (W : Window m r)

theorem rangeEq {u} (hu : u ∈ W.seen) : Set.range (W.v u) = Set.range (W.block u) := by
  rw [← (r.σ (m.label u)).surjective.range_comp (W.v u)]
  rcases W.order _ hu with h|h
  · rw [h]
  · rw [h, (Equiv.swap (0 : Fin 4) 1).surjective.range_comp]

theorem simple {u} (hu : u ∈ W.seen) : Function.Injective (W.v u) := by
  have hb := W.l.ball.simple _ (W.mem _ hu)
  have hc : Function.Injective (W.v u ∘ r.σ (m.label u)) := by
    rcases W.order _ hu with h|h
    · rw [h]; exact hb
    · rw [h]; exact hb.comp (Equiv.swap _ _).injective
  intro i j
  obtain ⟨i,rfl⟩ := (r.σ (m.label u)).surjective i
  obtain ⟨j,rfl⟩ := (r.σ (m.label u)).surjective j
  exact fun h => congrArg _ (hc h)

/-- A face crossing in a simplex cannot stay in that simplex, even if it
    does so in the quotient. -/
theorem different {f : Face U} (hu : f.1 ∈ W.seen) (hw : (R.mate f).1 ∈ W.seen) :
    W.block (R.mate f).1 ≠ W.block f.1 := by
  intro he
  have h := W.unique hw hu he
  apply R.different f
  refine Prod.ext h ?_
  by_contra ht
  have e := W.across f hu hw _ ht
  rw [h] at e
  have hh := W.simple hu e
  exact ht ((Glue.transport R f).injective
    (hh.symm.trans (Glue.transport_missed R f).symm))

def a (z : Flag U) := W.v z.1.1 (Slot.endVertex z false)
def b (z : Flag U) := W.v z.1.1 (Slot.endVertex z true)

theorem axial (z : Flag U) :
    Glue.lookup (edge R) z.1.1 (Slot.endVertex z false) (Slot.endVertex z true) = edge R z :=
  Glue.lookup_vertex (edge_connected R) z.1 z.2

theorem incident {z : Flag U} (hz : z.1.1 ∈ W.seen) {u} (hu : u ∈ W.seen)
    (hc : Ball.contains (W.block u) (W.a z) (W.b z)) :
    ∃ k : Flag U, edge R k = edge R z ∧ k.1.1 = u := by
  unfold Ball.contains at hc
  rw [← W.rangeEq hu] at hc
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hc
  have he := W.sameEdge _ hz _ hu _ _ i j (Slot.distinct_ends z) hi.symm hj.symm
  exact ⟨mark (u,Glue.index i j), he.symm.trans (axial z),rfl⟩

/-- Closing a whole orbit forces the corresponding edge to be inner.
    The second block is obtained by crossing the very face that witnesses
    the putative boundary. -/
theorem internal {z : Flag U} (full : ∀ k, edge R k = edge R z → k.1.1 ∈ W.seen)
    (next : ∀ k, edge R k = edge R z → ∀ i, (R.mate (k.1.1,i)).1 ∈ W.seen) :
    Ball.inner W.l.ball (W.a z) (W.b z) := by
  have hz := full z rfl
  refine ⟨(W.simple hz).ne (Slot.distinct_ends z),⟨W.block z.1.1,W.mem _ hz,?_⟩,?_⟩
  · rw [Ball.contains,← W.rangeEq hz]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  rintro ⟨c,_,t,⟨ht,hc,hct⟩,uniq⟩
  obtain ⟨u,hu,rfl⟩ := W.allBlocks _ ht
  obtain ⟨k,hk,hku⟩ := W.incident hz hu hc
  unfold Ball.contains at hc
  rw [← W.rangeEq hu] at hc hct
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hc
  obtain ⟨d,hd⟩ := hct
  have pick : ∀ i j d : Fin 4, ∃ p, i ≠ p ∧ j ≠ p ∧ d ≠ p := by decide
  obtain ⟨p,hpi,hpj,hpd⟩ := pick i j d
  let f : Face U := (u,p)
  have hw : (R.mate f).1 ∈ W.seen := by
    have hh := next k hk p
    rw [hku] at hh
    exact hh
  apply W.different (f := f) hu hw
  apply uniq
  rw [Ball.contains,← W.rangeEq hw]
  exact ⟨W.mem _ hw,
    ⟨⟨_,(W.across f hu hw _ hpi).symm.trans hi⟩,⟨_,(W.across f hu hw _ hpj).symm.trans hj⟩⟩,
    ⟨_,(W.across f hu hw _ hpd).symm.trans hd⟩⟩

end Window
end CFMP7.Combinatorics

