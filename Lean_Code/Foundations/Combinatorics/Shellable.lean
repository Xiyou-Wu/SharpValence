import Lean_Code.Foundations.Shared.Ball

/-! A combinatorial shelling criterion. All intermediate complexes use
the same ambient set of vertices, including unused vertices. One-face
moves introduce a fresh tip, two-face moves seal the old shared edge. -/
namespace CFMP7.Combinatorics
open Ball
open scoped Classical

inductive Shellable {V : Type} : Ball.Complex V → Prop
  | single {D : Ball.Complex V} {t : Tet V} (hb : D.blocks = {t}) : Shellable D
  | cap {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : Shellable D)
      (hf : outer D a b c) (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : Shellable E
  | hinge {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : Shellable D)
      (hc : outer D a b c) (hd : outer D a b d)
      (fresh : ∀ s ∈ D.blocks, ¬ contains s c d)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d})
      (sealed : inner E a b) : Shellable E

end CFMP7.Combinatorics

