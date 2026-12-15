import Lean_Code.Proofs.Quant.Stable

/-! R2 Lemma ch:real, interaction kernels on an ordered pair of tickets. -/
noncomputable section
namespace CFMPA.Quant.Physical.Style
open Kind Finset
open scoped Classical

def kind : Style → Kind
  | middle true => J
  | middle false => I
  | outside _ => K
  | cut _ => M
  | free _ => N
  | _ => I

def ordinary : Style → Prop
  | angle | radial _ => False
  | _ => True

def diag (a : Style) : ℝ := (D a.kind : ℝ)/10000

def off (a b : Style) : ℝ :=
  (C (if a.kind = I then b.kind else a.kind) : ℝ)/10000

def onRow (a : Style) (r s : Bool) (i j : ℕ) : ℝ :=
  if r = s then
    (if i = j then (a.spawn r i).diag + (if r then 0 else 1) else 0) +
    (if i+1 = j ∨ j+1 = i then off (a.spawn r i) (a.spawn s j) else 0)
  else 0

def across (a b : Style) (u r s : Bool) (i j : ℕ) : ℝ :=
  let l := tip a.last u
  let k := tip b.last (!u)
  if r = false ∧ s = false then
    (if i = l ∧ j = k then (middle true).diag + 1 else 0) +
    (if i = l ∧ StepTo j k (!u) ∨ StepTo i l u ∧ j = k then off (middle true) (middle false) else 0)
  else 0

def cost (a b : Style) (K : Bool → Bool → ℕ → ℕ → ℝ) : ℝ :=
  ∑ r : Bool, ∑ i ∈ range (a.last+1), ∑ s : Bool, ∑ j ∈ range (b.last+1),
    a.rate i * b.rate j * K r s i j

def Compatible (a b : Style) (u : Bool) : Prop :=
  a.ordinary ∧ b.ordinary ∧ a.openEnd u = true ∧ b.openEnd (!u) = true ∧
  (a = middle false ∨ b = middle false)

end CFMPA.Quant.Physical.Style
