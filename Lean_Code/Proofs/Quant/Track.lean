import Lean_Code.Foundations.Combinatorics.FlowCollarStep

/-! R2 §5. Interface between the expansion of a sphere and the ordered
spokes. False denotes the left face, true the right face. The old center
is endpoint false, the old leaf is endpoint true. Paths are numbered from
zero through last inclusive, with the two apices at 0 and last.
Values at other natural numbers are immaterial. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V W : Type} {D : Ball.Complex V} {E : Ball.Complex W}

structure Ray (D : Ball.Complex V) where
  c : V
  d : V
  side : Bool → V
  inj : Function.Injective side
  faces : ∀ b, outer D c d (side b)
  all : ∀ z, outer D c d z → ∃ b, side b = z
  short : valence D c d ≤ 3

def Ray.endAt (r : Ray D) (b : Bool) := if b then r.d else r.c
def Ray.edge (r : Ray D) : Set V := {r.c,r.d}
def Ray.tri (r : Ray D) (b : Bool) : Set V := {r.c,r.d,r.side b}
def Ray.last (r : Ray D) := 5 - valence D r.c r.d
def Ray.apex (r : Ray D) (b : Bool) := if b then r.last else 0
def Ray.inner (r : Ray D) (i : ℕ) := 0 < i ∧ i < r.last
def StepTo (i j : ℕ) (b : Bool) : Prop := if b then i+1 = j else j+1 = i

structure Track (D : Ball.Complex V) (E : Ball.Complex W) (inc : V ↪ W) where
  pt : Ray D → ℕ → W
  child : Ray D → Bool → ℕ → Ray E
  fresh : ∀ r i, i ≤ r.last → pt r i ∉ Set.range inc
  face : ∀ r i, i ≤ r.last → Ball.face E (inc r.c) (inc r.d) (pt r i)
  first : ∀ r b i, i ≤ r.last → (child r b i).c = inc (r.endAt b)
  second : ∀ r b i, i ≤ r.last → (child r b i).d = pt r i
  price : ∀ r b i, i ≤ r.last →
    valence E (inc (r.endAt b)) (pt r i) = if i = 0 ∨ i = r.last then 3 else 2
  distinct : ∀ r i j, i ≤ r.last → j ≤ r.last → pt r i = pt r j → i = j
  collision : ∀ r s i j, i ≤ r.last → j ≤ s.last → pt r i = pt s j →
    r.edge = s.edge ∨ ∃ b e, i = r.apex b ∧ j = s.apex e ∧ r.tri b = s.tri e
  one_inner : ∀ r s b i j u, i ≤ r.last → j ≤ s.last →
    (child r b i).side u = pt s j → r.inner i ∨ s.inner j
  adjacent : ∀ r s b i j u, r.inner i → j ≤ s.last →
    (child r b i).side u = pt s j →
    r.edge = s.edge ∨ ∃ e, s.apex e = j ∧ pt s j = pt r (r.apex u)
  order : ∀ r b i j u, i ≤ r.last → j ≤ r.last →
    (child r b i).side u = pt r j →
    StepTo i j u ∧ (child r b j).side (!u) = pt r i
  opposite : ∀ r s b c u v, r.edge ≠ s.edge → r.tri u = s.tri v →
    r.endAt b = s.endAt c →
    (child r b (r.apex u)).side (!u) = (child s c (s.apex v)).side v ∧
    (child r b (r.apex u)).side u = (child s c (s.apex v)).side (!v)

  other : ∀ r b i u, i ≤ r.last → (child r b i).side u ∉ Set.range inc

end CFMPA.Quant.Physical
