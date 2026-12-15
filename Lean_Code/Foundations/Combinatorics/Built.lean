import Lean_Code.Foundations.Combinatorics.Enlarge
import Lean_Code.Foundations.Combinatorics.ShellDegree
import Lean_Code.Foundations.Assembly.Exhaust

/-! R1 §1. The actual length of the current open fan is the incoming
    valence. Closing it adds exactly one block. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {k : ℕ}

namespace Hinge.Chain
variable (c : Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks)

include chain allSeg in
theorem degree : valence D (t 0) (t 1) = k+1 := by
  choose s hs he using chain
  have inj : Function.Injective s := by
    intro i j h
    exact c.seg_inj ((he i).symm.trans ((congrArg Set.range h).trans (he j)))
  have ht : D.blocks.filter (fun u => contains u (t 0) (t 1)) = univ.image s := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hc⟩ := mem_filter.mp hu
      obtain ⟨i,hi⟩ := allSeg u hu hc
      exact mem_image.mpr ⟨i,mem_univ _,D.once _ (hs i) _ hu ((he i).trans hi.symm)⟩
    · intro hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨hs _,?_⟩
      rw [contains,he]
      exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  rw [valence,ht,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

include chain allSeg fresh hb in
theorem degree_after : valence E (t 0) (t 1) = k+2 := by
  have hn : t ∉ D.blocks.filter (fun u => contains u (t 0) (t 1)) :=
    fun ht => fresh _ (mem_filter.mp ht).1 ⟨⟨2,rfl⟩,⟨3,rfl⟩⟩
  have ht : contains t (t 0) (t 1) := ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  rw [valence,hb,filter_insert,if_pos ht,card_insert_of_notMem hn]
  exact congrArg Nat.succ (c.degree chain allSeg)

include chain allSeg fresh hb in
theorem shell_degree (prev : ShellDegree D) (long : 5 ≤ k) : ShellDegree E := by
  have hc := c.outside chain allSeg 0 (Or.inl rfl)
  have hd := c.outside chain allSeg _ (Or.inr rfl)
  rw [c.left_end] at hc
  rw [c.right_end] at hd
  refine .hinge prev hc hd fresh hb ?_ (c.closes chain allSeg fresh hb) ?_
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  · rw [c.degree_after chain allSeg fresh hb]
    omega

end Hinge.Chain

/-- Both certificates can be advanced by the same individual move. -/
def Built (D : Ball.Complex V) := Construction D ∧ ShellDegree D

namespace Built

theorem single (hb : D.blocks = {t}) : Built D :=
  ⟨.single hb,.single hb⟩

theorem cap {a b c d : V} (old : Built D) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : Built E :=
  ⟨.cap old.1 hf fresh hb hr,.cap old.2 hf fresh hb hr⟩

theorem hinge (old : Built D) (c : Hinge.Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks) (long : 5 ≤ k) : Built E :=
  ⟨.hinge old.1 c chain allSeg fresh hb,c.shell_degree chain allSeg fresh hb old.2 long⟩

theorem shell (h : Built D) : Shellable D := h.1.shellable

variable [Fintype V]

theorem qualified (h : Built D) (used : ∀ x, Used D x)
    (orient : ∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s →
      ∀ x y z, oriented t x y z → ¬oriented s x y z) : Qualified D :=
  h.1.qualified used orient h.2.high

def level (h : Built D) (used : ∀ x, Used D x)
    (orient : ∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s →
      ∀ x y z, oriented t x y z → ¬oriented s x y z) : Assembly.Level :=
  ⟨V,inferInstance,D,h.qualified used orient⟩

end Built
end CFMP7.Combinatorics

