import Lean_Code.Foundations.Flow.WaveLayout

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Curvature Combinatorics Wave Finset
open scoped Classical

abbrev Adj {V : Type} (D : Ball.Complex V) := Wave.Edge D
abbrev Axis (V : Type) := Fin 2 → V
def bar (i : Fin 2) : Fin 2 := 1 - i

theorem other : ∀ i j : Fin 2, i ≠ j → j = bar i := by decide
theorem diff : ∀ i : Fin 2, i ≠ bar i := by decide

variable {V : Type} {D : Ball.Complex V} {X Y : Axis V} {x y a b z w u : V}

structure Frame (D : Ball.Complex V) (X Y : Axis V) : Prop where
  left : inner D (X 0) (X 1)
  right : inner D (Y 0) (Y 1)
  cross : ∀ i j, Adj D (X i) (Y j)

theorem Frame.rev (h : Frame D X Y) : Frame D Y X :=
  ⟨h.right,h.left,fun i j => (h.cross j i).flip⟩

theorem Frame.axis (h : Frame D X Y) (i : Fin 2) : Adj D (X i) (X (bar i)) := by
  fin_cases i
  · exact ⟨h.left.1,h.left.2.1⟩
  exact Wave.Edge.flip (show Adj D (X 0) (X 1) from ⟨h.left.1,h.left.2.1⟩)

theorem Frame.tri (h : Frame D X Y) (hl : LongConstruction D) (i j : Fin 2) :
    face D (X i) (X (bar i)) (Y j) :=
  flag (from_long hl) hl.shell (h.axis i) (h.cross _ _) (h.cross _ _)

theorem Frame.clear (h : Frame D X Y) (hl : LongConstruction D)
    (hz : face D (X 0) (X 1) z) (ha : Adj D (Y 0) z) (hb : Adj D (Y 1) z) : False :=
  no_link_triangle hl (h.tri hl 0 0) (h.tri hl 0 1) hz (h.rev.axis 0) ha hb

theorem around (h : face D (X 0) (X 1) z) (i : Fin 2) :
    face D (X i) (X (bar i)) z := by
  fin_cases i
  · exact h
  exact swap h

theorem atRoot (h : face D (X 0) (X 1) z) (i : Fin 2) : Adj D (X i) z :=
  Wave.front (edge_symm (around h i))

variable [Fintype V]

theorem across (hl : LongConstruction D) (hz : face D x y z) (ya : Adj D y a)
    (za : z ≠ a) (hu : u ∈ outside D x y z) (au : Adj D a u) : Adj D z a := by
  obtain ⟨hf,ne,no⟩ := outside_mem hu
  exact (square (from_long hl) hl.shell (Wave.front (Wave.turn hz)) (Wave.front (Wave.turn hf)) au.flip
    ya.flip ne.symm za).resolve_left no

theorem spoke_new (h : Frame D X Y) (hl : LongConstruction D) (i : Fin 2)
    (hz : face D (X 0) (X 1) z) (nz : ∀ j, z ≠ Y j)
    (hu : u ∈ outside D (X i) (X (bar i)) z) (hw : face D (Y 0) (Y 1) u) : False := by
  have he (j) := (across hl (around hz i) (h.cross _ j) (nz j) hu (atRoot hw j)).flip
  exact h.clear hl hz (he 0) (he 1)

theorem cross_separate (h : Frame D X Y) (hl : LongConstruction D) (i j : Fin 2)
    (hz : face D (X 0) (X 1) z) (nz : ∀ k, z ≠ Y k)
    (hw : face D (Y 0) (Y 1) w) (nw : ∀ k, w ≠ X k)
    (hu : u ∈ outside D (X i) (X (bar i)) z)
    (hv : u ∈ outside D (Y j) (Y (bar j)) w) : False := by
  obtain ⟨fu,ny,ey⟩ := outside_mem hu
  obtain ⟨fv,nb,eb⟩ := outside_mem hv
  have xu := Wave.front (edge_symm fu)
  have au := Wave.front (edge_symm fv)
  have az := (across hl (around hz i) (h.cross _ j) (nz j) hu au).flip
  have xw := (across hl (around hw j) (h.rev.cross _ i) (nw i) hv xu).flip
  have fy := edge_symm (h.tri hl i j)
  have fb := swap (edge_symm (h.rev.tri hl j i))
  have fz := flag (from_long hl) hl.shell (h.cross i j) az (atRoot hz i)
  have fw := flag (from_long hl) hl.shell (h.cross i j) (atRoot hw j) xw
  have ft := flag (from_long hl) hl.shell (h.cross i j) au xu
  have yb := h.cross (bar i) (bar j)
  have bw := atRoot hw (bar j)
  have wu := Wave.front (Wave.turn fv)
  have uz := (Wave.front (Wave.turn fu)).flip
  have zy := (atRoot hz (bar i)).flip
  have wz : w ≠ z := by
    rintro rfl
    exact h.clear hl hz (atRoot hw 0) (atRoot hw 1)
  rcases pentagon (from_long hl) hl.shell yb bw wu uz zy (nw _).symm nb.symm wz ny (nz _)
    with e|e|e|e|e
  · exact no_link_triangle hl fy fb fw yb e bw
  · exact eb e
  · exact no_link_triangle hl fw ft fz wu e uz
  · exact ey e.flip
  exact no_link_triangle hl fz fy fb zy e yb

def Safe (D : Ball.Complex V) (x y a u : V) :=
  u ∈ outside D x y a ∧ u ∉ rivals D x y a

theorem safe_disjoint (hl : LongConstruction D) (ha : face D x y a)
    (hz : face D x y z) (ne : a ≠ z) (hs : Safe D x y a u)
    (hu : u ∈ outside D x y z) : False := hs.2 (competitor hl ha hz hs.1 hu ne).2

theorem outside_of_excluded (hu : face D x a u) (xy : Adj D x y) (ay : Adj D a y)
    (by' : Adj D b y) (nu : u ≠ y) (nb : u ≠ b) (hr : u ∉ rivals D a b x) :
    u ∈ outside D x y a := by
  refine mem_sdiff.mpr ⟨mem_link.mpr hu,?_⟩
  intro he
  have hh := mem_third.mp ((mem_insert.mp he).resolve_left nu)
  exact hr (mem_biUnion.mpr ⟨y,mem_third.mpr ⟨ay,by',xy⟩,
    mem_erase.mpr ⟨nb,mem_third.mpr ⟨hh.2.2,hh.1,hh.2.1⟩⟩⟩)

theorem private_waist (h : Frame D X Y) (hl : LongConstruction D) (q : Qualified D)
    (i j : Fin 2) (hi : inner D (X i) (Y j)) :
    ∃ u, Safe D (X i) (X (bar i)) (Y j) u ∧ Safe D (Y j) (Y (bar j)) (X i) u := by
  let A := insert (X (bar i)) (rivals D (X i) (X (bar i)) (Y j))
  let B := insert (Y (bar j)) (rivals D (Y j) (Y (bar j)) (X i))
  have ha : A.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (rivals_card hl q (h.tri hl i j)) 1)
  have hb : B.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (rivals_card hl q (h.rev.tri hl j i)) 1)
  have hc := (hl.high _ _ hi).trans (valence_le_link q hi.1)
  have hd := card_union_le A B
  obtain ⟨u,hu⟩ := not_subset.mp (show ¬ link D (X i) (Y j) ⊆ A ∪ B from by
    intro sub; have := card_le_card sub; omega)
  obtain ⟨fu,hm⟩ := hu
  simp only [A,B,mem_union,mem_insert,not_or] at hm
  have hf := mem_link.mp fu
  exact ⟨u,⟨outside_of_excluded hf (h.axis _) (h.rev.cross _ _) (h.rev.cross _ _)
    hm.1.1 hm.2.1 hm.2.2,hm.1.2⟩,outside_of_excluded (swap hf) (h.rev.axis _)
    (h.cross _ _) (h.cross _ _) hm.2.1 hm.1.1 hm.1.2,hm.2.2⟩

end CFMP7.Flow.DoubleStep
