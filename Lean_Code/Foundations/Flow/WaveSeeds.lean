import Lean_Code.Foundations.Flow.WaveClique
import Lean_Code.Foundations.Flow.HallSeeds

/-! No overlap or disjointness assumption is needed to start a double
    star on a ball constructed by long-chain closures. -/
namespace CFMP7.Flow.Wave
open Ball Combinatorics Curvature Finset
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {t v : Tet V} {x : V}

theorem opposite_disjoint (h : LongConstruction D) (ht : t ∈ D.blocks)
    (hi : Function.Injective v) (hm : ∀ i, v i ∈ Set.range t)
    (hx : face D (v 0) (v 1) x) (hy : face D (v 2) (v 3) x) : False := by
  have E (i : Fin 4) : Edge D x (v i) := by
    fin_cases i
    · exact (front (edge_symm hx)).flip
    · exact (front (turn hx)).flip
    · exact (front (edge_symm hy)).flip
    · exact (front (turn hy)).flip
  have eq : univ.image v = univ.image t := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      obtain ⟨j,hj⟩ := hm i
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    simp [card_image_of_injective _ hi,card_image_of_injective _ (D.simple _ ht)]
  apply no_extension (from_long h) h.shell ht x
  intro i
  have hu : t i ∈ univ.image v := eq.symm ▸ mem_image_of_mem t (mem_univ _)
  obtain ⟨j,_,he⟩ := mem_image.mp hu
  rw [← he]
  exact E j

variable [Fintype V] [DecidableEq V]

theorem marks_disjoint (h : LongConstruction D) (ht : t ∈ D.blocks) (a : Pair) :
    Disjoint (marksAt D (axes t a) 0 1) (marksAt D (axes t a) 2 3) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact opposite_disjoint h ht (Ball.axes_inj (D.simple _ ht) a) (axes_mem t a)
    (mem_link.mp (mem_sdiff.mp hx).1) (mem_link.mp (mem_sdiff.mp hy).1)

theorem seed (h : LongConstruction D) (q : Qualified D)
    (ht : t ∈ D.blocks) (a : Pair) (hi : Inside D t a.1) :
    ∃ f : Split V, SeedOK D (axes t a) f := by
  apply (axes_seed_iff q ht a hi).2
  rw [disjoint_iff_inter_eq_empty.mp (marks_disjoint h ht a),card_empty]
  have h1 := h.high _ _ (axes_lower a hi)
  have he : inner D (axes t a 2) (axes t a 3) := by
    obtain ⟨j,b⟩ := a
    cases b
    · exact hi.2
    · exact hi.1
  have h2 := h.high _ _ he
  omega

end CFMP7.Flow.Wave
