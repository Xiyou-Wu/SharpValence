import Lean_Code.Foundations.Flow.LinkChords

/-! Breadth-first development with all predecessors retained.
    A node records a marked vertex and the entire set of its
    predecessors. The root is fixed on each development. -/
namespace CFMP7.Flow.Wave
open Ball Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a b c d o : V}

def Edge (D : Ball.Complex V) (x y : V) := x ≠ y ∧ ∃ t ∈ D.blocks, contains t x y

theorem Edge.flip (h : Edge D a b) : Edge D b a := by
  obtain ⟨ne,t,ht,x,y⟩ := h
  exact ⟨ne.symm,t,ht,y,x⟩

theorem front (h : face D a b c) : Edge D a b := by
  obtain ⟨ne,_,_,t,ht,hc,_⟩ := h
  exact ⟨ne,t,ht,hc⟩

theorem turn (h : face D a b c) : face D b c a := edge_symm (swap h)

theorem apex (h : Good D a) (ab : face D a b c)
    (ac : face D a c d) (ad : face D a b d) : face D b c d := by
  obtain ⟨_,_,_,bc,bd,cd,t,ht,_,hb,hc,hd⟩ := h.filled ab ac (edge_symm ad)
  exact ⟨bc,bd,cd,t,ht,⟨hb,hc⟩,hd⟩

def Node (V : Type) : ℕ → Type
  | 0 => V
  | n+1 => V × Set (Node V n)

def val : {n : ℕ} → Node V n → V
  | 0, x => x
  | _+1, x => (show V × _ from x).1

def prev (x : Node V (n+1)) : Set (Node V n) := (show V × _ from x).2

def Peer (D : Ball.Complex V) : {n : ℕ} → Node V n → Node V n → Prop
  | 0, _, _ => False
  | _+1, x, y => ∃ p ∈ prev x, p ∈ prev y ∧ face D (val p) (val x) (val y)

def Clear (D : Ball.Complex V) : {n : ℕ} → Node V n → V → Prop
  | 0, _, _ => True
  | _+1, x, a => ∀ p ∈ prev x, val p ≠ a ∧ ¬face D (val x) (val p) a

def Next (D : Ball.Complex V) (x : Node V n) (w : V) :=
  Edge D (val x) w ∧ Clear D x w

def add (D : Ball.Complex V) (S : Set (Node V n)) (x : Node V n) (w : V) :
    Node V (n+1) :=
  (show V × Set (Node V n) from (w,{y | y = x ∨ y ∈ S ∧ Peer D x y ∧ face D (val x) (val y) w}))

def Live (D : Ball.Complex V) (o : V) : (n : ℕ) → Set (Node V n)
  | 0 => {show Node V 0 from o}
  | n+1 => {y | ∃ x ∈ Live D o n, ∃ w, Next D x w ∧ y = add D (Live D o n) x w}

def child (D : Ball.Complex V) (o : V) (x : Node V n) := add D (Live D o n) x

variable {x y : Node V n}

@[simp] theorem child_val (D : Ball.Complex V) (o : V) (x : Node V n) (w : V) :
    val (child D o x w) = w := rfl

theorem child_prev {w : V} :
    y ∈ prev (child D o x w) ↔ y = x ∨ y ∈ Live D o n ∧ Peer D x y ∧ face D (val x) (val y) w :=
  Iff.rfl

theorem child_live (hx : x ∈ Live D o n) (hw : Next D x a) :
    child D o x a ∈ Live D o (n+1) := by
  rw [Live]
  exact ⟨x,hx,a,hw,rfl⟩

theorem Peer.flip (h : Peer D x y) : Peer D y x := by
  cases n with
  | zero => simp [Peer] at h
  | succ n =>
    rw [Peer] at h ⊢
    obtain ⟨p,h1,h2,hf⟩ := h
    exact ⟨p,h2,h1,edge_symm hf⟩

theorem Peer.edge (h : Peer D x y) : Edge D (val x) (val y) := by
  cases n with
  | zero => simp [Peer] at h
  | succ n =>
    rw [Peer] at h
    obtain ⟨p,_,_,hf⟩ := h
    exact front (turn hf)

theorem Peer.block (h : Peer D x y) : ¬ Clear D x (val y) := by
  cases n with
  | zero => simp [Peer] at h
  | succ n =>
    rw [Peer] at h
    rw [Clear]
    obtain ⟨p,hp,_,hf⟩ := h
    exact fun hh => (hh _ hp).2 (swap hf)

def Coherent (D : Ball.Complex V) (o : V) (n : ℕ) : Prop :=
  ∀ ⦃x⦄, x ∈ Live D o (n+1) → ∀ ⦃p⦄, p ∈ prev x →
    p ∈ Live D o n ∧ Next D p (val x) ∧ x = child D o p (val x)

theorem Coherent.near (h : Coherent D o n) {x : Node V (n+1)}
    (hx : x ∈ Live D o (n+1)) {p q : Node V n} (hp : p ∈ prev x) (hq : q ∈ prev x)
    (ne : p ≠ q) : Peer D p q ∧ face D (val x) (val p) (val q) := by
  have eq := (h hx hp).2.2
  rw [eq] at hq
  obtain ⟨_,h1,h2⟩ := (child_prev.mp hq).resolve_left ne.symm
  exact ⟨h1,turn (turn h2)⟩

end CFMP7.Flow.Wave
