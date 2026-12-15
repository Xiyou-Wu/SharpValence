import Lean_Code.Proofs.Quant.Begin

/-! R2 Lemma ch:real. A ticket records one contribution to a directed
spoke. Repeated tickets landing on the same physical edge are retained;
their agreement is the induction invariant. Virtual positions and their
adjacency are defined without reference to a sphere. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V W X : Type} {D : Ball.Complex V} {E : Ball.Complex W}

def tip (last : ℕ) (u : Bool) := if u then last else 0

/-- Flow labels are none (angular), some 0 and some 1 (radial). -/
structure Program (X : Type) where
  last : X → ℕ
  flow : X → Option ℕ
  dir : X → Bool
  mark : X → Bool → Bool → Prop
  same : X → X → Prop
  refl : ∀ i, same i i
  near : X → X → Bool → Prop

namespace Program
variable (p : Program X)

def ban (i : X) (u : Bool) := ∃ b, p.mark i u b

structure Ticket where
  parent : X
  role : Bool
  slot : ℕ
  le : slot ≤ p.last parent
  ok : ∀ u, slot = tip (p.last parent) u → ¬p.ban parent u

def junction (i j : X) (u v : Bool) : Prop :=
  v = !u ∧ p.flow i = p.flow j ∧ p.dir i = p.dir j ∧ p.near i j u

def equivalent (x y : p.Ticket) :=
  (p.same x.parent y.parent ∧ x.role = y.role ∧ x.slot = y.slot) ∨
  (x.role = false ∧ y.role = false ∧ ∃ u v,
    x.slot = tip (p.last x.parent) u ∧ y.slot = tip (p.last y.parent) v ∧
    p.junction x.parent y.parent u v)

theorem equivalent_refl (x : p.Ticket) : p.equivalent x x :=
  Or.inl ⟨p.refl _,rfl,rfl⟩

def neighbors (x y : p.Ticket) (u : Bool) : Prop :=
  ∃ e f : p.Ticket, p.equivalent x e ∧ p.equivalent y f ∧
    (p.same e.parent f.parent ∧ p.same f.parent e.parent) ∧ e.role = f.role ∧ StepTo e.slot f.slot u

def next : Program p.Ticket where
  last x := if x.slot = 0 ∨ x.slot = p.last x.parent then 2 else 3
  flow x := p.flow x.parent
  dir x := p.dir x.parent ^^ x.role
  mark x u b := b = false ∧ p.mark x.parent u x.role ∧
    StepTo x.slot (tip (p.last x.parent) u) u
  same := p.equivalent
  refl := p.equivalent_refl
  near := p.neighbors

def Agrees (p : Program X) (i j : X) :=
  p.same i j ∧ p.flow i = p.flow j ∧ p.dir i = p.dir j ∧ p.mark i = p.mark j

def Block (p : Program X) (r : X → Ray D) (i j : X) (u : Bool) : Prop :=
  p.ban i u ∧ p.flow j = none ∧
    ∀ b c, (r i).endAt b = (r j).endAt c → p.mark i u b

def Meet (p : Program X) (r : X → Ray D) (i j : X) (u v : Bool) :=
  (p.junction i j u v ∧ (r i).c = (r j).c ∧ ¬p.ban i u ∧ ¬p.ban j v) ∨
  (p.ban i u ∧ p.ban j v) ∨ p.Block r i j u ∨ p.Block r j i v

structure Realizes (p : Program X) (r : X → Ray D) : Prop where
  length : ∀ i, (r i).last = p.last i
  edge : ∀ i j, (r i).edge = (r j).edge → r i = r j ∧ p.Agrees i j
  meet : ∀ i j u v, (r i).edge ≠ (r j).edge → (r i).tri u = (r j).tri v →
    p.Meet r i j u v

variable {p} {r : X → Ray D} {inc : V ↪ W} (s : Track D E inc)
def draw (p : Program X) (r : X → Ray D) (x : p.Ticket) :=
  s.child (r x.parent) x.role x.slot

theorem limit (h : p.Realizes r) (x : p.Ticket) : x.slot ≤ (r x.parent).last :=
  (h.length _).symm ▸ x.le

theorem apex_eq (h : p.Realizes r) (i) (u) : (r i).apex u = tip (p.last i) u := by
  simp [Ray.apex,tip,h.length]

theorem draw_length (h : p.Realizes r) (x : p.Ticket) :
    (draw s p r x).last = p.next.last x := by
  unfold draw Ray.last
  rw [s.first _ _ _ (limit h x),s.second _ _ _ (limit h x),s.price _ _ _ (limit h x),
    h.length]
  simp only [next]
  split <;> rfl

theorem draw_first (h : p.Realizes r) (x : p.Ticket) :
    (draw s p r x).c = inc ((r x.parent).endAt x.role) := s.first _ _ _ (limit h x)

theorem draw_second (h : p.Realizes r) (x : p.Ticket) :
    (draw s p r x).d = s.pt (r x.parent) x.slot := s.second _ _ _ (limit h x)

end Program
end CFMPA.Quant.Physical
