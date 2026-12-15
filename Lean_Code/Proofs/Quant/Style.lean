import Lean_Code.Proofs.Quant.Tower
import Lean_Code.Proofs.Quant.Split

/-! R2 ch:first and hc:split as normalized rows on the physical tickets.
Left and right ends are now encoded by the face bit (false = left). -/
noncomputable section
namespace CFMPA.Quant.Physical
open scoped Classical
open Kind

inductive Style
  | angle
  | radial (i : Fin 7)
  | middle (high : Bool)
  | outside (u : Bool)
  | cut (u : Bool)
  | free (u : Bool)
  deriving DecidableEq, Repr

namespace Style

def last : Style → ℕ
  | angle => 4
  | outside _ | middle true => 2
  | _ => 3

def mark : Style → Bool → Bool → Prop
  | radial i => fun u b => Omit i u ∧ b = true
  | cut v => fun u b => u = v ∧ b = false
  | _ => fun _ _ => False

def openEnd : Style → Bool → Bool
  | angle => fun _ => false
  | radial i => fun u => !(if u then i == 6 else i == 0)
  | middle _ => fun _ => true
  | outside v | cut v | free v => fun u => !(u == v)

def value : Style → List ℕ
  | angle => [1830,2110,2120,2110,1830]
  | radial i => match i.val with
    | 0 => [0,250,250,0]
    | 1 => [470,525,525,280]
    | 2 => [310,600,600,290]
    | 3 => [300,600,600,300]
    | 4 => [290,600,600,310]
    | 5 => [280,525,525,470]
    | _ => [0,250,250,0]
  | middle h => if h then shares J else shares I
  | outside u => if u then (shares K).reverse else shares K
  | cut u => if u then (shares M).reverse ++ [0] else 0 :: shares M
  | free u => if u then (shares N).reverse else shares N

def rate (a : Style) (i : ℕ) := (a.value[i]?.getD 0 : ℝ) / a.value.sum

def spawn (a : Style) (b : Bool) (i : ℕ) : Style :=
  if i = 0 ∨ i = a.last then
    let u := decide (i = a.last)
    if !b && a.openEnd u then middle true else outside u
  else
    let u := decide (i+1 = a.last)
    if a.mark u b then cut u
    else if a.mark u (!b) then free u
    else middle false

theorem total (a : Style) :
    0 < a.value.sum ∧ a.value.length = a.last + 1 := by
  cases a with
  | radial i => fin_cases i <;> decide
  | angle => decide
  | _ b => cases b <;> decide

theorem zero_on_mark {a : Style} {u b} (hm : a.mark u b) :
    a.rate (tip a.last u) = 0 := by
  cases a with
  | radial i =>
    rcases hm.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [rate,value,tip,last]
  | cut v =>
    obtain ⟨rfl,rfl⟩ := hm
    cases u <;> norm_num [rate,value,tip,last,shares]
  | _ => exact False.elim hm

theorem rate_nonneg (a : Style) (i : ℕ) : 0 ≤ a.rate i := by
  unfold rate
  positivity

theorem normalized (a : Style) :
    ∑ i ∈ Finset.range (a.last + 1), a.rate i = 1 := by
  have he : ∑ i ∈ Finset.range (a.last + 1), a.value[i]?.getD 0 = a.value.sum := by
    cases a with
    | radial i => fin_cases i <;> decide +kernel
    | angle => decide +kernel
    | _ b => cases b <;> decide +kernel
  simp only [rate,← Finset.sum_div,← Nat.cast_sum,he]
  exact div_self (by exact_mod_cast (total a).1.ne')

theorem spawn_last (a : Style) (b : Bool) (i : ℕ) :
    (a.spawn b i).last = if i = 0 ∨ i = a.last then 2 else 3 := by
  simp only [spawn]
  split_ifs <;> rfl

theorem spawn_mark (a : Style) (b : Bool) (i : ℕ) (u v : Bool) (hi : i ≤ a.last) :
    (a.spawn b i).mark u v ↔
      v = false ∧ a.mark u b ∧ StepTo i (tip a.last u) u := by
  cases a with
  | radial k =>
    by_cases h : k = 0
    · subst k
      cases u <;> cases v <;> cases b <;>
        simp [spawn,mark,tip,last,StepTo,Omit] <;> split_ifs <;> simp <;> simp [last] at hi <;> omega
    by_cases j : k = 6
    · subst k
      cases u <;> cases v <;> cases b <;>
        simp [spawn,mark,tip,last,StepTo,Omit] <;> split_ifs <;> simp <;> simp [last] at hi <;> omega
    simp [spawn,mark,Omit,h,j]; split_ifs <;> simp
  | cut c =>
    cases v <;> cases c <;> cases u <;> cases b <;>
      simp [spawn,mark,tip,last,StepTo] <;> split_ifs <;> simp <;> simp [last] at hi <;> omega
  | _ => simp [spawn,mark]; split_ifs <;> simp

end Style

def style : ∀ n, X n → Style :=
  Nat.rec (fun i : Root => match i with
    | none => Style.angle
    | some (_,j) => Style.radial j)
    (fun n old (x : (p n).Ticket) => (old x.parent).spawn x.role x.slot)

theorem aligned (n : ℕ) (x : X n) :
    (p n).last x = (style n x).last ∧ (p n).mark x = (style n x).mark := by
  induction n with
  | zero =>
    change Root at x
    rcases x with _|⟨b,i⟩ <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    change (p n).Ticket at x
    obtain ⟨hl,hm⟩ := ih x.parent
    change (p n).next.last x = ((style n x.parent).spawn x.role x.slot).last ∧
      (p n).next.mark x = ((style n x.parent).spawn x.role x.slot).mark
    constructor
    · simp [Program.next,hl,Style.spawn_last]
    funext u v
    exact propext (by rw [Style.spawn_mark _ _ _ _ _ (hl ▸ x.le)]; simp [Program.next,hm,hl])

def share (n : ℕ) (x : (p n).Ticket) := (style n x.parent).rate x.slot

theorem share_nonneg (n : ℕ) (x : (p n).Ticket) : 0 ≤ share n x := Style.rate_nonneg _ _
theorem share_flip (n : ℕ) (x : (p n).Ticket) : share n x.flip = share n x := rfl

end CFMPA.Quant.Physical
