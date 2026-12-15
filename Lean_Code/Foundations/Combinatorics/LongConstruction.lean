import Lean_Code.Foundations.Combinatorics.BuildStep

noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V}

inductive LongConstruction {V : Type} : Ball.Complex V → Prop
  | single {D : Ball.Complex V} {t : Tet V} (hb : D.blocks = {t}) : LongConstruction D
  | cap {D E : Ball.Complex V} {t : Tet V} {a b c d : V} (prev : LongConstruction D)
      (hf : outer D a b c) (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
      (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : LongConstruction E
  | hinge {D E : Ball.Complex V} {t : Tet V} {k : ℕ} (prev : LongConstruction D)
      (c : Hinge.Chain t k)
      (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
      (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
        ∃ i, Set.range s = Set.range (c.seg i))
      (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
      (hb : E.blocks = insert t D.blocks) (long : 5 ≤ k) : LongConstruction E


namespace LongConstruction

theorem built (h : LongConstruction D) : Built D := by
  induction h with
  | single hb => exact .single hb
  | cap _ hf fresh hb hr ih => exact .cap ih hf fresh hb hr
  | hinge _ c chain allSeg fresh hb long ih => exact .hinge ih c chain allSeg fresh hb long

theorem shell (h : LongConstruction D) : Shellable D := h.built.shell

theorem high (h : LongConstruction D) : ∀ x y, inner D x y → 7 ≤ valence D x y :=
  h.built.2.high

end LongConstruction
end CFMP7.Combinatorics

