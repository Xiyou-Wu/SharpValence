import Lean_Code.Proofs.Quant.Root
import Lean_Code.Proofs.Cover.Track

/-! R2 ch:real. The construction on every actual expansion tower. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical

def schedule : ℕ → Σ X : Type, Program X :=
  Nat.rec ⟨Root,root⟩ (fun _ q => ⟨q.2.Ticket,q.2.next⟩)

abbrev X (n : ℕ) := (schedule n).1
abbrev p (n : ℕ) : Program (X n) := (schedule n).2

def ticketFinite {Y : Type} [Fintype Y] (q : Program Y) : Fintype q.Ticket := by
  let encode : q.Ticket → Σ i : Y, Bool × Fin (q.last i + 1) :=
    fun z => ⟨z.parent,z.role,⟨z.slot,Nat.lt_succ_iff.mpr z.le⟩⟩
  apply Fintype.ofInjective encode
  rintro ⟨i,b,j,hj,h⟩ ⟨k,c,l,hl,h'⟩ he
  simp [encode] at he
  obtain ⟨rfl,he⟩ := he
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

instance finiteX : ∀ n : ℕ, Fintype (X n) :=
  Nat.rec (inferInstance : Fintype Root) (fun n ih => @ticketFinite _ ih (p n))

def Program.Ticket.flip {Y : Type} {q : Program Y} (x : q.Ticket) : q.Ticket :=
  {x with role := !x.role}

variable {T : Type} [Fintype T] {Q : Flags.Pairing T}
structure Tower (Q : Flags.Pairing T) [Fintype T] where
  stage : ℕ → Stage Q
  step : ∀ n, Stage.Rise (stage n) (stage (n+1))
  start : Begin (stage 0).ball

namespace Tower
variable (w : Tower Q)

def track (n : ℕ) := CFMPA.Cover.Lane.build (w.step n)

def r : ∀ n, X n → Ray (w.stage n).ball :=
  Nat.rec w.start.rays (fun n old => Program.draw (w.track n) (p n) old)

theorem realizes (n : ℕ) : (p n).Realizes (w.r n) := by
  induction n with
  | zero => exact w.start.placed
  | succ n ih => exact Program.advance (w.track n) ih

theorem disjoint (n : ℕ) (x y : (p n).Ticket)
    (he : (w.r (n+1) x).d = (w.r (n+1) y).d) :
    (p (n+1)).flow x = (p (n+1)).flow y := by
  change (Program.draw (w.track n) (p n) (w.r n) _).d = (Program.draw (w.track n) (p n) (w.r n) _).d at he
  rw [Program.draw_second _ (w.realizes n),Program.draw_second _ (w.realizes n)] at he
  exact Program.new_disjoint (x := x) (y := y) _ (w.realizes n) he

end Tower
end CFMPA.Quant.Physical
