import Lean_Code.Foundations.Combinatorics.AxisPath

/-! A trace of the actual shelling. The predicate records which axes
    are sealed and at which degrees. This allows transfer of labels from
    the old blocks through all intermediate steps. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V : Type} {D E G : Ball.Complex V} {P Q : V → V → ℕ → Prop}

inductive Added (P : V → V → ℕ → Prop) (D : Ball.Complex V) : Ball.Complex V → Prop
  | refl : Added P D D
  | cap {E G : Ball.Complex V} {a b c d : V} {t : Tet V}
      (prev : Added P D E) (ho : outer E a b c)
      (fresh : ∀ s ∈ E.blocks, d ∉ Set.range s)
      (hb : G.blocks = insert t E.blocks) (hr : Set.range t = {a,b,c,d}) : Added P D G
  | hinge {E G : Ball.Complex V} {a b x y : V} {k : ℕ} {t : Tet V}
      (prev : Added P D E) (p : AxisPath E a b x y k)
      (fresh : ∀ s ∈ E.blocks, ¬ contains s x y)
      (hb : G.blocks = insert t E.blocks) (hr : Set.range t = {a,b,x,y})
      (rule : P a b (k+2)) : Added P D G

namespace Added

theorem sub (h : Added P D E) : D.blocks ⊆ E.blocks := by
  induction h with
  | refl => exact Subset.rfl
  | cap _ _ _ hb _ ih | hinge _ _ _ hb _ _ ih =>
    rw [hb]
    exact Subset.trans ih (subset_insert _ _)

theorem join (h : Added P D E) (g : Added Q E G) (f : ∀ a b n, Q a b n → P a b n) :
    Added P D G := by
  induction g with
  | refl => exact h
  | cap _ ho hf hb hr ih => exact .cap ih ho hf hb hr
  | hinge _ p hf hb hr r ih => exact .hinge ih p hf hb hr (f _ _ _ r)

theorem mono (h : Added P D E) (f : ∀ a b n, P a b n → Q a b n) : Added Q D E :=
  Added.join .refl h f

end Added
end CFMP7.Combinatorics
