import Lean_Code.Foundations.Combinatorics.Growing

/-! Read the marked ring in one window. The order follows the actual
    face permutations. Each step keeps both endpoints and carries
    the opposite vertex into the third vertex of the next entrance. -/
noncomputable section
namespace CFMP7.Combinatorics.Window
open Flags Assembly Marking
open scoped Classical
variable {T U : Type} {P : Realization.Pairing T} {Q : Pairing T} {R : Pairing U}
  {m : Marking R Q} {r : Relabel P (Glue.pairing Q)}
  (W : Window m r)

def c (z : Flag U) := W.v z.1.1 (vertex (back (localOf z)))
def d (z : Flag U) := W.v z.1.1 z.1.2

theorem range_flag {z : Flag U} (hz : z.1.1 ∈ W.seen) :
    Set.range ![W.a z,W.b z,W.c z,W.d z] = Set.range (W.block z.1.1) := by
  have he : ![W.a z,W.b z,W.c z,W.d z] = W.v z.1.1 ∘ Slot.order (localOf z) := by
    funext i
    fin_cases i <;> rfl
  rw [he,(Slot.order_bijective _).2.range_comp,W.rangeEq hz]

theorem third {z : Flag U} (hz : z.1.1 ∈ W.seen) (hg : (G R z).1.1 ∈ W.seen) :
    W.c (G R z) = W.c z := by
  have ne : ∀ i j, vertex (i,j) ≠ i := by decide
  have h : prev (G R z).2 = R.perm z.1 (prev z.2) := by
    rw [show prev z.2 = next (next z.2) from (by decide : ∀ i, prev i = next (next i)) _,
      R.reverses]
    rfl
  unfold c localOf back
  rw [h,W.across z.1 hz hg _ (ne _ _),Glue.transport_vertex]
  rfl

theorem step {z : Flag U} (hz : z.1.1 ∈ W.seen) (hg : (G R (B z)).1.1 ∈ W.seen) :
    W.a (G R (B z)) = W.a z ∧ W.b (G R (B z)) = W.b z ∧ W.c (G R (B z)) = W.d z := by
  refine ⟨(W.end_G (z := B z) hz hg true).trans
    (congrArg (W.v z.1.1) (Slot.B_end z false)),
    (W.end_G (z := B z) hz hg false).trans
    (congrArg (W.v z.1.1) (Slot.B_end z true)),?_⟩
  rw [W.third (z := B z) hz hg]
  exact congrArg (W.v z.1.1)
    (congrArg (fun p => p.2.2.1) (other_vertices (localOf z)))

variable {e : Edge R} (full : ∀ k, edge R k = e → k.1.1 ∈ W.seen)
include full

theorem ordered (i : ℕ) :
    W.a (upper e i) = W.a (start e) ∧ W.b (upper e i) = W.b (start e) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have H := W.step (z := upper e i) (full _ (upper_edge e i)) (full _ (upper_edge e (i+1)))
    exact ⟨H.1.trans ih.1,H.2.1.trans ih.2⟩

theorem ordered_range (i : ℕ) :
    Set.range ![W.a (start e),W.b (start e),W.c (upper e i),W.c (upper e (i+1))] =
      Set.range (W.block (upper e i).1.1) := by
  have H := W.step (z := upper e i) (full _ (upper_edge e i)) (full _ (upper_edge e (i+1)))
  have ht : W.c (upper e (i+1)) = W.d (upper e i) := H.2.2
  rw [ht,← (W.ordered full i).1,← (W.ordered full i).2]
  exact W.range_flag (z := upper e i) (full _ (upper_edge e i))

omit full in
theorem same_pos {z k : Flag U} (hz : z.1.1 ∈ W.seen) (he : z.1.1 = k.1.1)
    (ha : W.a z = W.a k) (hb : W.b z = W.b k) :
    position (m.flag z) = position (m.flag k) := by
  unfold a at ha
  unfold b at hb
  rw [← he] at ha hb
  refine Prod.ext (congrArg m.label he) ?_
  change slot (localOf z) = slot (localOf k)
  rw [← Glue.index_vertex,← Glue.index_vertex (localOf k)]
  exact congrArg₂ Glue.index (W.simple hz ha) (W.simple hz hb)

variable [Fintype T]

theorem injective_blocks :
    Function.Injective (fun i : Fin (Spec.degree P (m.down r e)) => W.block (upper e i).1.1) := by
  intro i j h
  have he := W.unique (full _ (upper_edge e i)) (full _ (upper_edge e j)) h
  have hp := W.same_pos (z := upper e i) (k := upper e j) (full _ (upper_edge e i)) he
    ((W.ordered full i).1.trans (W.ordered full j).1.symm)
    ((W.ordered full i).2.trans (W.ordered full j).2.symm)
  exact m.atPos_inj r e (Subtype.ext (congrArg r.symm.slot hp))

end CFMP7.Combinatorics.Window

