import Lean_Code.Proofs.Quant.Color

/-! R2 ch:first. The eight colors are issued only to the selected leaf
copies, before applying the common kernel in every later generation. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset
open scoped Classical

def endpoint (i : Fin 4) (k : Bool) : Fin 7 :=
  ⟨if k then i.val+2 else i.val+1,by split <;> omega⟩

def dyeStart (s : Bool) (i : Fin 4) (k : Bool) (y : root.Ticket) : ℝ :=
  if y.parent = some (s,endpoint i k) ∧ y.role = true ∧ y.slot = (if k then 0 else 3)
    then 0.028 else 0

def tintStart (s : Bool) (y : root.Ticket) : ℝ :=
  match y.parent with
  | none => 0
  | some (b,i) => if b = s ∧ y.role = true then colored i y.slot else 0

def propagate (f : X 1 → ℝ) : ∀ n : ℕ, X (n+1) → ℝ :=
  Nat.rec f (fun n old (x : (p (n+1)).Ticket) => old x.parent * share (n+1) x)

def afterOne (f : X 1 → ℝ) : ∀ n : ℕ, X n → ℝ
  | 0 => fun _ => 0
  | n+1 => propagate f n

def dye (s : Bool) (i : Fin 4) (k : Bool) := afterOne (dyeStart s i k)
def tint (s : Bool) := afterOne (tintStart s)

theorem afterOne_step (f : X 1 → ℝ) {n : ℕ} (h : 1 ≤ n) (x : (p n).Ticket) :
    afterOne f (n+1) x = afterOne f n x.parent * share n x := by
  cases n
  · omega
  · rfl

theorem afterOne_nonneg {f : X 1 → ℝ} (h : ∀ x, 0 ≤ f x) (n) (x : X n) :
    0 ≤ afterOne f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    induction n with
    | zero => exact h x
    | succ n ih =>
      change (p (n+1)).Ticket at x
      exact mul_nonneg (ih x.parent) (share_nonneg _ x)

theorem tint_nonneg (s : Bool) (n) (x : X n) : 0 ≤ tint s n x := by
  apply afterOne_nonneg
  intro y
  unfold tintStart
  split
  · exact le_rfl
  unfold colored
  split_ifs <;> norm_num

theorem dye_nonneg (s : Bool) (i k) (n) (x : X n) : 0 ≤ dye s i k n x := by
  apply afterOne_nonneg
  intro y
  unfold dyeStart
  split_ifs <;> norm_num

end CFMPA.Quant.Physical
