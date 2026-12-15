import Lean_Code.Foundations.Flow.Adjacency
import Lean_Code.Foundations.Flow.Front

/-! R1 277–286. From the two disjoint outer chains of the reopened
    double star select five marks on each axis, including its extremes. -/
namespace CFMP7.Flow
open CFMP7.Ball CFMP7.Annulus CFMP7.Combinatorics.Layer Finset
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V}

structure Chains (D : Ball.Complex V) (v : Tet V) where
  x : Fin (valence D (v 0) (v 1) - 2) → V
  y : Fin (valence D (v 2) (v 3) - 2) → V
  ix : Function.Injective x
  iy : Function.Injective y
  sep : ∀ i j, x i ≠ y j
  fx : ∀ i, x i ∉ Set.range v
  fy : ∀ i, y i ∉ Set.range v
  sx : ∀ i, face D (v 0) (v 1) (x i)
  sy : ∀ i, face D (v 2) (v 3) (y i)

def emptyBatch (x y : Fin 5 → V) : Split V :=
  ⟨x,y,0,Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem Chains.seed_ok (C : Chains D v)
    {x : Fin 5 → Fin (valence D (v 0) (v 1) - 2)}
    {y : Fin 5 → Fin (valence D (v 2) (v 3) - 2)}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    SeedOK D v (emptyBatch (C.x ∘ x) (C.y ∘ y)) := by
  have hd : Disjoint (univ.image (C.x ∘ x)) (univ.image (C.y ∘ y)) := by
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,he⟩ := mem_image.mp h2
    exact C.sep (x i) (y j) he.symm
  refine ⟨?_,?_,fun i => C.sx _,fun i => C.sy _⟩
  · simp only [Ball.old, emptyBatch, card_union_of_disjoint hd,
      card_image_of_injective _ (C.ix.comp hx), card_image_of_injective _ (C.iy.comp hy)]
    simp
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact C.fx _
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact C.fy _

theorem Chains.select [Fintype V] (C : Chains D v) (q : Qualified D)
    (hu : inner D (v 0) (v 1)) (ha : inner D (v 2) (v 3)) :
    ∃ (x : Fin 5 → Fin (valence D (v 0) (v 1) - 2))
      (y : Fin 5 → Fin (valence D (v 2) (v 3) - 2)),
      (x 0).val = 0 ∧ (x 4).val = valence D (v 0) (v 1) - 3 ∧
      (y 0).val = 0 ∧ (y 4).val = valence D (v 2) (v 3) - 3 ∧
      SeedOK D v (emptyBatch (C.x ∘ x) (C.y ∘ y)) := by
  obtain ⟨x,hx,x0,x4⟩ := CFMP7.Combinatorics.Layer.outer (q.2.2.2 _ _ hu)
  obtain ⟨y,hy,y0,y4⟩ := CFMP7.Combinatorics.Layer.outer (q.2.2.2 _ _ ha)
  exact ⟨x,y,x0,x4,y0,y4,C.seed_ok hx hy⟩

theorem Chains.bare [Fintype V] (C : Chains D v) (q : Qualified D)
    (hu : inner D (v 0) (v 1)) (ha : inner D (v 2) (v 3))
    (sx : ∀ i, rim D (v 0) (C.x i) ∧ rim D (C.x i) (v 1))
    (sy : ∀ i, rim D (v 2) (C.y i) ∧ rim D (C.y i) (v 3))
    (hw : ∀ j, rim D (waist v j).1 (waist v j).2) :
    ∃ g : Split V, Valid D v g ∧ Paid g ∧ inserted g = ∅ := by
  obtain ⟨x,y,_,_,_,_,h⟩ := C.select q hu ha
  exact no_replacement h ⟨fun i => sx (x i),fun i => sy (y i)⟩ hw

end
end CFMP7.Flow
