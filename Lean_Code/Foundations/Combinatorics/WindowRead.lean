import Lean_Code.Foundations.Combinatorics.Window

noncomputable section
namespace CFMP7.Combinatorics.Window
open Flags Assembly
open scoped Classical
variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}
  (W : Window m r)

def value (p : W.l.Rep) (z : Flag U) := Ball.X p.val (W.a z) (W.b z)

private theorem symm {V : Type} (p : V → Ball.V3) (x y : V) :
    Ball.X p x y = Ball.X p y x := congrArg Neg.neg (Ball.lorentz_comm _ _)

theorem value_B (p : W.l.Rep) (z : Flag U) : W.value p (B z) = W.value p z := by
  have ea : W.a (B z) = W.b z := congrArg (W.v z.1.1) (Slot.B_end z true)
  have eb : W.b (B z) = W.a z := congrArg (W.v z.1.1) (Slot.B_end z false)
  rw [value,ea,eb,symm]
  rfl

theorem end_G {z : Flag U} (hz : z.1.1 ∈ W.seen) (hg : (G R z).1.1 ∈ W.seen)
    (s : Bool) :
    W.v (G R z).1.1 (Slot.endVertex (G R z) (!s)) = W.v z.1.1 (Slot.endVertex z s) := by
  have ne : ∀ i j, vertex (i,j) ≠ i := by decide
  unfold Slot.endVertex
  rw [Slot.G_end, W.across z.1 hz hg _ (ne _ _), Glue.transport_vertex]
  rfl

theorem value_G (p : W.l.Rep) {z : Flag U} (hz : z.1.1 ∈ W.seen)
    (hg : (G R z).1.1 ∈ W.seen) : W.value p (G R z) = W.value p z := by
  have ea : W.a (G R z) = W.b z := W.end_G hz hg true
  have eb : W.b (G R z) = W.a z := W.end_G hz hg false
  rw [value,ea,eb,symm]
  rfl

theorem agree (p : W.l.Rep) {z : Flag U}
    (full : ∀ k, edge R k = edge R z → k.1.1 ∈ W.seen)
    (k : Flag U) (hk : edge R k = edge R z) : W.value p k = W.value p z := by
  have h := (edge_connected R).reach z k hk
  induction h with
  | start => rfl
  | @flip k _ ih =>
    rw [W.value_B]
    exact ih (((edge_connected R).b k).symm.trans hk)
  | @cross k _ ih =>
    have he := ((edge_connected R).g k).symm.trans hk
    rw [W.value_G p (full k he) (full _ hk)]
    exact ih he

theorem value_index (p : W.l.Rep) (u : U) (i j : Fin 4) (ne : i ≠ j) :
    W.value p (mark (u,Glue.index i j)) = Ball.X p.val (W.v u i) (W.v u j) := by
  have h : ∀ i j : Fin 4, i ≠ j →
      let q := pick (Glue.index i j)
      (vertex q = i ∧ vertex (turn q) = j) ∨ (vertex q = j ∧ vertex (turn q) = i) := by decide
  let q := pick (Glue.index i j)
  change Ball.X p.val (W.v u (vertex q)) (W.v u (vertex (turn q))) = _
  rcases h i j ne with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
  · rw [e,f,symm]

theorem value_slot (p : W.l.Rep) (u : U) (i : Fin 6) :
    W.value p (mark (u,(r.slot (m.label u,i)).2)) =
      sixAt p.val (W.v u ∘ r.σ (m.label u)) i := by
  have ne : ∀ i, (Slot.endpoints i).1 ≠ (Slot.endpoints i).2 := by decide
  exact W.value_index p u _ _ ((r.σ _).injective.ne (ne i))

theorem value_ge_one (p : W.l.Rep) {z : Flag U} (hz : z.1.1 ∈ W.seen) : 1 ≤ W.value p z := by
  have h := p.property.2.1 (W.a z) (W.b z) ((W.simple hz).ne (Slot.distinct_ends z))
  unfold value
  split at h
  · exact h.ge
  · exact h.le

theorem flip_read {V : Type} (p : V → Ball.V3) (t : Ball.Tet V) :
    sixAt p (t ∘ Equiv.swap 0 1) = sixAt p t ∘ flipSix := by
  funext i
  fin_cases i
  · exact symm p (t 1) (t 0)
  all_goals rfl

theorem read_block (p : W.l.Rep) {u : U} (hu : u ∈ W.seen)
    (v : Fin 6 → ℝ) (hv : ∀ i, v i = W.value p (mark (u,(r.slot (m.label u,i)).2))) :
    InLevel W.l p v := by
  have he : v = sixAt p.val (W.v u ∘ r.σ (m.label u)) := funext fun i =>
    (hv i).trans (W.value_slot p u i)
  refine ⟨W.block u,W.mem _ hu,?_⟩
  rcases W.order _ hu with h|h
  · left; rw [he,h]
  · right; rw [he,h,flip_read]

end CFMP7.Combinatorics.Window

