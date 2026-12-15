import Lean_Code.Foundations.Combinatorics.ShellOrientation
import Lean_Code.Foundations.Combinatorics.BuildStep

/-! Local order and length checks are sufficient to build an oriented
qualified ball. No orientation predicate on the final block set is an input. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset Winding.Relative
open scoped Classical
variable {V W : Type} {D E : Ball.Complex V} {t : Tet V} {k : ℕ}

theorem ShellOrientation.embed (f : V ↪ W) (h : Coherent D) :
    Coherent (enlarge f D) := by
  intro t ht w hw n x y z u v
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
  obtain ⟨σ,hσ,rfl,rfl,rfl⟩ := u
  obtain ⟨τ,hτ,hx,hy,hz⟩ := v
  apply h _ hr _ hs (fun e => n (by rw [e])) _ _ _ ⟨σ,hσ,rfl,rfl,rfl⟩
  exact ⟨τ,hτ,f.injective hx,f.injective hy,f.injective hz⟩

theorem Opposes.first {w : Tet V} (hw : w ∈ D.blocks)
    (ho : oriented w (t 1) (t 0) (t 2)) : Opposes D t (t 0) (t 1) (t 2) :=
  ⟨w,hw,.inr ⟨ho,1,map_one _,rfl,rfl,rfl⟩⟩

def OrientedConstruction (D : Ball.Complex V) := Built D ∧ Coherent D

namespace OrientedConstruction

theorem single (hb : D.blocks = {t}) : OrientedConstruction D :=
  ⟨.single hb,ShellOrientation.single hb⟩

theorem shell (old : OrientedConstruction D) : Shellable D := old.1.shell

theorem enlarge (f : V ↪ W) (h : OrientedConstruction D) :
    OrientedConstruction (enlarge f D) :=
  ⟨h.1.enlarge f,ShellOrientation.embed f h.2⟩

variable [Fintype V]

theorem cap {a b c d : V} (old : OrientedConstruction D) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d})
    (ho : Opposes D t a b c) : OrientedConstruction E :=
  ⟨old.1.cap hf fresh hb hr, ShellOrientation.extend (Step.cap hf fresh hb hr) old.2 ho⟩

theorem hinge (old : OrientedConstruction D) (c : Hinge.Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks) (long : 5 ≤ k)
    (ho : Opposes D t (t 0) (t 1) (t 2)) : OrientedConstruction E := by
  refine ⟨old.1.hinge c chain allSeg fresh hb long,?_⟩
  have hc := c.outside chain allSeg 0 (Or.inl rfl)
  have hd := c.outside chain allSeg _ (Or.inr rfl)
  rw [c.left_end] at hc
  rw [c.right_end] at hd
  refine ShellOrientation.extend (Step.hinge hc hd fresh hb ?_
    (c.closes chain allSeg fresh hb)) old.2 ho
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem qualified (h : OrientedConstruction D) (used : ∀ x, Used D x) :
    Qualified D := h.1.qualified used h.2

def level (h : OrientedConstruction D) (used : ∀ x, Used D x) :
    Assembly.Level := h.1.level used h.2

end OrientedConstruction
end CFMP7.Combinatorics

