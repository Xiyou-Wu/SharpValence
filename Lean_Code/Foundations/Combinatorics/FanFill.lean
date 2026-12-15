import Lean_Code.Foundations.Combinatorics.OrientedStep
import Lean_Code.Foundations.Combinatorics.Added
import Lean_Code.Foundations.Combinatorics.LongConstruction

/-! Complete an open fan by a prescribed list of fresh private vertices
and its last gap. All tetrahedra have actual compatible orientations. -/
noncomputable section
namespace CFMP7.Combinatorics.AxisPath
open Ball Hinge Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {a b x y z : V} {k : ℕ}

variable (p : AxisPath D a b x y k)

def extend (fresh : ∀ s ∈ D.blocks, z ∉ Set.range s)
    {w : Tet V} (hb : E.blocks = insert w D.blocks)
    (hw : Set.range w = Set.range ![a,b,y,z]) : AxisPath E a b x z (k+1) where
  c := p.longer fresh
  chain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨_,by rw [hb]; exact mem_insert_self _ _,by rw [p.last fresh,hw]⟩
    · obtain ⟨s,hs,hh⟩ := p.chain j
      exact ⟨s,by rw [hb]; exact mem_insert_of_mem hs,by rw [p.kept]; exact hh⟩
  allSeg := by
    intro s hs hc
    rw [hb,mem_insert] at hs
    rcases hs with rfl|hs
    · exact ⟨Fin.last _,by rw [p.last fresh,hw]⟩
    · obtain ⟨i,hi⟩ := p.allSeg _ hs hc
      exact ⟨i.castSucc,by rw [p.kept]; exact hi⟩

include p in
theorem gap (fresh : ∀ s ∈ D.blocks, z ∉ Set.range s)
    {w : Tet V} (hb : E.blocks = insert w D.blocks)
    (hw : Set.range w = Set.range ![a,b,y,z]) :
    ∀ s ∈ E.blocks, ¬ contains s x z := by
  intro s hs hc
  rw [hb,mem_insert] at hs
  rcases hs with rfl|hs
  · have hh := hc.1
    rw [hw] at hh
    obtain ⟨i,hi⟩ := hh
    have h := p.left.1
    fin_cases i
    · exact h.2.1 hi
    · exact h.2.2.1 hi
    · exact p.apart hi.symm
    · exact (p.new_ne fresh).2.2.2 hi.symm
  · exact fresh _ hs hc.2

def pieces (a b x : V) : V → List V → Set (Set V)
  | y, [] => {{a,b,x,y}}
  | y, z :: L => insert {a,b,y,z} (pieces a b x z L)

def supports (D : Ball.Complex V) := Set.range (fun u : ↥D.blocks => Set.range u.val)

theorem supports_insert {w : Tet V} (hb : E.blocks = insert w D.blocks) :
    supports E = insert (Set.range w) (supports D) := by
  ext s
  constructor
  · rintro ⟨⟨u,hu⟩,rfl⟩
    rw [hb,mem_insert] at hu
    rcases hu with rfl|hu
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨u,hu⟩,rfl⟩
  · rintro (rfl|⟨⟨u,hu⟩,rfl⟩)
    · exact ⟨⟨_,by rw [hb]; exact mem_insert_self _ _⟩,rfl⟩
    · exact ⟨⟨u,by rw [hb]; exact mem_insert_of_mem hu⟩,rfl⟩

theorem used_insert {w : Tet V} (hb : E.blocks = insert w D.blocks) (v : V) :
    Used E v ↔ Used D v ∨ v ∈ Set.range w := by
  simp only [Used,hb,mem_insert]
  constructor
  · rintro ⟨t,rfl|ht,h⟩
    · exact Or.inr h
    · exact Or.inl ⟨_,ht,h⟩
  · rintro (⟨t,ht,h⟩|h)
    · exact ⟨_,Or.inr ht,h⟩
    · exact ⟨_,Or.inl rfl,h⟩

include p in
theorem existing : Used D a ∧ Used D b ∧ Used D x ∧ Used D y := by
  obtain ⟨s,hs,⟨ha,hb⟩,hx⟩ := p.left.1.2.2.2
  obtain ⟨u,hu,_,hy⟩ := p.right.1.2.2.2
  exact ⟨⟨s,hs,ha⟩,⟨s,hs,hb⟩,⟨s,hs,hx⟩,⟨u,hu,hy⟩⟩

include p in
theorem long_close (old : LongConstruction D) {w : Tet V}
    (hw : w = ![a,b,x,y] ∨ w = transposeAxis ![a,b,x,y])
    (hb : E.blocks = insert w D.blocks)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s x y) (long : 5 ≤ k) :
    LongConstruction E := by
  rcases hw with rfl|rfl
  · exact .hinge old p.c p.chain p.allSeg fresh hb long
  · refine .hinge old p.c.transpose ?_ ?_ fresh hb long
    · intro i
      rw [p.c.range_seg_transpose]
      exact p.chain i
    · intro s hs hc
      obtain ⟨i,hi⟩ := p.allSeg _ hs ⟨hc.2,hc.1⟩
      exact ⟨i,by rw [p.c.range_seg_transpose,hi]⟩

variable [Fintype V]
include p in
theorem fill_trace (old : OrientedConstruction D) (sh : LongConstruction D) (L : List V)
    (fresh : ∀ v ∈ L, ¬ Used D v) (nd : L.Nodup)
    (long : 5 ≤ k + L.length)
    (gap0 : L = [] → ∀ s ∈ D.blocks, ¬ contains s x y) :
    ∃ E : Ball.Complex V, OrientedConstruction E ∧ LongConstruction E ∧ D.blocks ⊆ E.blocks ∧
      supports E = supports D ∪ pieces a b x y L ∧
      (∀ v, Used E v ↔ Used D v ∨ v ∈ L) ∧
      inner E a b ∧ valence E a b = k + L.length + 2 ∧
      Added (fun u v n => u = a ∧ v = b ∧ n = k + L.length + 2) D E := by
  induction L generalizing D y k with
  | nil =>
    obtain ⟨E,w,hw,hb,hE,hi,hv⟩ := old.add_hinge p.c p.chain p.allSeg
      (gap0 rfl) (by simpa using long)
    have he : Set.range w = {a,b,x,y} := by
      rcases hw with rfl|rfl
      · exact block_range _ _ _ _
      · rw [range_transpose,block_range]
    refine ⟨E,hE,p.long_close sh hw hb (gap0 rfl) (by simpa using long),
      by rw [hb]; exact subset_insert _ _,?_,?_,hi,hv,
      .hinge .refl p (gap0 rfl) hb he ⟨rfl,rfl,rfl⟩⟩
    · rw [supports_insert hb,he,pieces]
      ext
      simp
    · intro v
      rw [used_insert hb,he]
      obtain ⟨ha,hb,hx,hy⟩ := p.existing
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,List.not_mem_nil,or_false]
      grind

  | cons z L ih =>
    have hfr : ∀ s ∈ D.blocks, z ∉ Set.range s :=
      fun s hs h => fresh _ List.mem_cons_self ⟨s,hs,h⟩
    obtain ⟨F,w,hw,hb,hF⟩ := old.add_cap (t := ![a,b,y,z]) p.right hfr
    have he : Set.range w = Set.range ![a,b,y,z] := hw.elim
      (fun h => congrArg Set.range h) (fun h => h ▸ range_transpose _)
    have loc := he.trans (block_range _ _ _ _)
    have shF : LongConstruction F := .cap sh p.right hfr hb loc
    have hu (v) : Used F v ↔ Used D v ∨ v = z := by
      rw [used_insert hb,loc]
      obtain ⟨ha,hb,hx,hy⟩ := p.existing
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    have hf (v) (hv : v ∈ L) : ¬ Used F v := by
      rw [hu]
      exact not_or.mpr ⟨fresh v (List.mem_cons_of_mem _ hv),
        fun e => (List.nodup_cons.mp nd).1 (e ▸ hv)⟩
    obtain ⟨E,hE,shE,sub,hs,hh,hi,hv,trace⟩ := ih (p.extend hfr hb he) hF shF hf
      (List.nodup_cons.mp nd).2 (by simp only [List.length_cons] at long; omega)
      (fun _ => p.gap hfr hb he)
    refine ⟨E,hE,shE,Subset.trans (show D.blocks ⊆ F.blocks by rw [hb]; exact subset_insert _ _) sub,
      ?_,?_,hi,?_,?_⟩
    · rw [hs,supports_insert hb,loc,pieces]
      ext
      simp only [Set.mem_union,Set.mem_insert_iff]
      tauto
    · intro v
      rw [hh,hu,List.mem_cons,or_assoc]
    · rw [hv,List.length_cons]
      omega

    · refine Added.join (.cap .refl p.right hfr hb loc) trace ?_
      rintro u v n ⟨ha,hb,hn⟩
      exact ⟨ha,hb,by rw [hn,List.length_cons];omega⟩

include p in
theorem fill (old : OrientedConstruction D) (sh : LongConstruction D) (L : List V)
    (fresh : ∀ v ∈ L, ¬ Used D v) (nd : L.Nodup)
    (long : 5 ≤ k + L.length)
    (gap0 : L = [] → ∀ s ∈ D.blocks, ¬ contains s x y) :
    ∃ E : Ball.Complex V, OrientedConstruction E ∧ LongConstruction E ∧ D.blocks ⊆ E.blocks ∧
      supports E = supports D ∪ pieces a b x y L ∧
      (∀ v, Used E v ↔ Used D v ∨ v ∈ L) ∧
      inner E a b ∧ valence E a b = k + L.length + 2 := by
  obtain ⟨E,hE,hl,sub,hs,hu,hi,hv,_⟩ := p.fill_trace old sh L fresh nd long gap0
  exact ⟨E,hE,hl,sub,hs,hu,hi,hv⟩

end CFMP7.Combinatorics.AxisPath

