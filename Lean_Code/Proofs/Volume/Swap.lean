import Lean_Code.Proofs.Cover.Partition
import Lean_Code.Proofs.Quant.Dye

/-! R2 ch:products. Exchanging the cone bit commutes with refinement
and descends to an involution of the virtual positions at every depth. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset
open scoped Classical

structure Reflection {Y : Type} (q : Program Y) where
  act : Y → Y
  inv : Function.Involutive act
  last : ∀ x, q.last (act x) = q.last x
  mark : ∀ x, q.mark (act x) = q.mark x
  dir : ∀ x, q.dir (act x) = q.dir x
  flow : ∀ x y, q.flow (act x) = q.flow (act y) ↔ q.flow x = q.flow y
  same : ∀ x y, q.same (act x) (act y) ↔ q.same x y
  near : ∀ x y u, q.near (act x) (act y) u ↔ q.near x y u

namespace Reflection
variable {Y : Type} {q : Program Y} (s : Reflection q)

def lift (x : q.Ticket) : q.Ticket where
  parent := s.act x.parent
  role := x.role
  slot := x.slot
  le := by rw [s.last]; exact x.le
  ok := by simpa only [s.last,Program.ban,s.mark] using x.ok

theorem lift_inv : Function.Involutive s.lift := by
  rintro ⟨x,b,i,h,g⟩
  simp only [lift,s.inv x]

theorem equiv (x y : q.Ticket) :
    q.equivalent (s.lift x) (s.lift y) ↔ q.equivalent x y := by
  simp only [Program.equivalent,lift,Program.junction,s.same,s.last,s.flow,s.dir,s.near]

theorem near_aux (x y : q.Ticket) (u) (h : q.neighbors x y u) :
    q.neighbors (s.lift x) (s.lift y) u := by
  obtain ⟨a,b,ha,hb,⟨he,hf⟩,hr,ht⟩ := h
  exact ⟨s.lift a,s.lift b,(s.equiv _ _).mpr ha,(s.equiv _ _).mpr hb,
    ⟨(s.same _ _).mpr he,(s.same _ _).mpr hf⟩,hr,ht⟩

def next : Reflection q.next where
  act := s.lift
  inv := s.lift_inv
  last := by intro x; simp only [Program.next,lift,s.last]
  mark := by intro x; funext u b; simp only [Program.next,lift,s.mark,s.last]
  dir := by intro x; simp only [Program.next,lift,s.dir]
  flow x y := s.flow x.parent y.parent
  same := s.equiv
  near := by
    intro x y u
    refine ⟨fun h => ?_,s.near_aux x y u⟩
    have H := s.near_aux _ _ _ h
    rw [s.lift_inv x,s.lift_inv y] at H
    exact H

end Reflection

def flipCone : Root → Root
  | none => none
  | some (s,i) => some (!s,i)

def reflectRoot : Reflection root where
  act := flipCone
  inv := by rintro (_|⟨s,i⟩) <;> simp [flipCone]
  last := by rintro (_|⟨s,i⟩) <;> rfl
  mark := by rintro (_|⟨s,i⟩) <;> rfl
  dir _ := rfl
  flow := by
    rintro (_|⟨s,i⟩) (_|⟨t,j⟩) <;> simp [root,flipCone]
    cases s <;> cases t <;> decide
  same := by
    rintro (_|⟨s,i⟩) (_|⟨t,j⟩) <;> simp [root,flipCone]
  near := by
    rintro (_|⟨s,i⟩) (_|⟨t,j⟩) u <;> simp [root,flipCone]

def reflectCone : ∀ n : ℕ, Reflection (p n) :=
  Nat.rec reflectRoot (fun _ s => s.next)

def swap (n : ℕ) : X n ≃ X n :=
  (reflectCone n).inv.toPerm

theorem swap_role (n) (x : (p n).Ticket) :
    Program.Ticket.role (p := p n) (swap (n+1) x) = x.role := rfl

theorem swap_slot (n) (x : (p n).Ticket) :
    Program.Ticket.slot (p := p n) (swap (n+1) x) = x.slot := rfl

theorem swap_parent (n) (x : (p n).Ticket) :
    Program.Ticket.parent (p := p n) (swap (n+1) x) = swap n x.parent := rfl

def swapPosition (n : ℕ) : Position n → Position n :=
  Quotient.map (swap (n+1)) (fun x y h => ((reflectCone (n+1)).same x y).mpr h)

theorem swapPosition_inv (n) : Function.Involutive (swapPosition n) := by
  intro c
  obtain ⟨x,rfl⟩ := position_surjective n c
  exact congrArg (position n) ((reflectCone (n+1)).inv x)

def swapPos (n : ℕ) : Position n ≃ Position n := (swapPosition_inv n).toPerm

theorem swapPos_mk (n) (x : (p n).Ticket) :
    swapPos n (position n x) = position n (swap (n+1) x) := rfl

theorem group_swap (n) (f g : X (n+1) → ℝ)
    (h : ∀ x, f x = g (swap (n+1) x)) (c) :
    group n f c = group n g (swapPos n c) := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  unfold group
  refine Fintype.sum_equiv (show (p n).Ticket ≃ (p n).Ticket from swap (n+1)) _ _ ?_
  intro x
  change (if x.role = false ∧ position n x = c then f x else 0) =
    if x.role = false ∧ swapPos n (position n x) = swapPos n c then g (swap (n+1) x) else 0
  simp only [Equiv.apply_eq_iff_eq,h]

theorem swap_style (n) (x : X n) : style n (swap n x) = style n x := by
  induction n with
  | zero =>
    change Root at x
    rcases x with _|⟨s,i⟩ <;> rfl
  | succ n ih =>
    change (p n).Ticket at x
    exact congrArg (fun a : Style => a.spawn x.role x.slot) (ih x.parent)

theorem share_swap (n) (x : (p n).Ticket) : share n (swap (n+1) x) = share n x :=
  congrArg (fun a : Style => a.rate x.slot) (swap_style n x.parent)

theorem weight_swap (n) (x : X n) : weight (some 0) n x = weight (some 1) n (swap n x) := by
  induction n with
  | zero =>
    change Root at x
    change (if root.flow x = some 0 then initial x else 0) =
      (if root.flow (flipCone x) = some 1 then initial (flipCone x) else 0)
    rcases x with _|⟨s,i⟩
    · rfl
    cases s <;> rfl
  | succ n ih =>
    change (p n).Ticket at x
    exact congrArg₂ (· * ·) (ih x.parent) (share_swap n x).symm

theorem afterOne_swap (f g : X 1 → ℝ) (h : ∀ x, f x = g (swap 1 x)) (n) (x : X n) :
    afterOne f n x = afterOne g n (swap n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => exact h x
    | succ n ih =>
      change (p (n+1)).Ticket at x
      exact congrArg₂ (· * ·) (ih x.parent) (share_swap _ x).symm

theorem dye_swap (s i k n) (x : X n) : dye s i k n x = dye (!s) i k n (swap n x) := by
  apply afterOne_swap
  intro y
  change root.Ticket at y
  change dyeStart s i k y = dyeStart (!s) i k (reflectRoot.lift y)
  rcases y with ⟨_|⟨b,j⟩,r,l,h,q⟩ <;> simp [dyeStart,Reflection.lift,reflectRoot,flipCone]

theorem tint_swap (s n) (x : X n) : tint s n x = tint (!s) n (swap n x) := by
  apply afterOne_swap
  intro y
  change root.Ticket at y
  change tintStart s y = tintStart (!s) (reflectRoot.lift y)
  simp only [tintStart,Reflection.lift,reflectRoot]
  rcases y.parent with _|⟨b,j⟩ <;> simp [flipCone]

theorem group_weight_swap (n) (c) :
    group n (weight (some 0) (n+1)) c = group n (weight (some 1) (n+1)) (swapPos n c) :=
  group_swap n _ _ (weight_swap _) c

theorem group_dye_swap (s i k n c) :
    group n (dye s i k (n+1)) c = group n (dye (!s) i k (n+1)) (swapPos n c) :=
  group_swap n _ _ (dye_swap _ _ _ _) c

theorem group_tint_swap (s n c) :
    group n (tint s (n+1)) c = group n (tint (!s) (n+1)) (swapPos n c) :=
  group_swap n _ _ (tint_swap _ _) c

end CFMPA.Quant.Physical

