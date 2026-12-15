import Lean_Code.Foundations.Flow.SingleStepLayer

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {core : Set V} {src dst other alt tip mid : V}

structure Span (D : Ball.Complex V) (core : Set V) (src dst : V) : Prop where
  old : src ∈ core
  fresh : Bud D core dst
  adj : Edge D src dst

def Fork (D : Ball.Complex V) (core : Set V) (dst : V) :=
  ∃ left ∈ core, ∃ right ∈ core, ∃ pole ∈ core, left ≠ right ∧ left ≠ pole ∧ right ≠ pole ∧
    Edge D dst left ∧ Edge D dst right ∧ Edge D dst pole

variable (hl : LongConstruction D) (strip : Strip D core) (span : Span D core src dst)

include hl strip span in
theorem Span.back : ∃ other ∈ core, face D src other dst := by
  obtain ⟨other,hm,ne,adj⟩ := span.fresh.other src
  have old := projected hl strip.joined strip.tight span.fresh.2 span.old hm span.adj.flip adj
  exact ⟨_,hm,flag (from_long hl) hl.shell (old.resolve_left ne.symm) adj.flip span.adj⟩

include hl strip span in
theorem Span.old_pair (ho : other ∈ core) (fo : face D src other dst)
    (ha : alt ∈ core) (fa : face D src alt dst) (ne : alt ≠ other)
    (hm : mid ∈ core) (md : Edge D dst mid) (ms : mid ≠ src) : mid = other ∨ mid = alt := by
  have cliqueAt {left right} (hleft : left ∈ core) (hright : right ∈ core)
      (el : Edge D dst left) (er : Edge D dst right) (diff : left ≠ right) : Edge D left right :=
    (projected hl strip.joined strip.tight span.fresh.2 hleft hright el er).resolve_left diff
  by_contra! hn
  have eo := (front (turn fo)).flip
  have ea := (front (turn fa)).flip
  have fm := flag (from_long hl) hl.shell (cliqueAt span.old hm span.adj.flip md ms.symm) md.flip span.adj
  exact no_link_triangle hl (edge_symm fo) (edge_symm fa) (edge_symm fm)
    (cliqueAt ho ha eo ea ne.symm) (cliqueAt ho hm eo md hn.1.symm) (cliqueAt ha hm ea md hn.2.symm)

theorem Bud.unique (bud : Bud D (ringUp D core) tip) (ha : src ∈ core) (hb : other ∈ core)
    (es : Edge D tip src) (eo : Edge D tip other) : src = other := by
  by_contra ne
  exact bud.2 (.inr ⟨_,ha,_,hb,ne,es,eo⟩)

theorem Span.child (span : Span D core src dst) (hf : face D src dst tip)
    (out : tip ∉ ringUp D core) :
    Span D (ringUp D core) src tip ∧ Span D (ringUp D core) dst tip := by
  have se := front (edge_symm hf)
  have de := front (turn hf)
  have old : src ∈ ringUp D core := .inl span.old
  have bud : Bud D (ringUp D core) tip :=
    ⟨.inr ⟨_,old,_,span.fresh.1,span.adj.1,se.flip,de.flip⟩,out⟩
  exact ⟨⟨old,bud,se⟩,⟨span.fresh.1,bud,de⟩⟩

variable [Fintype V]

def openPorts (D : Ball.Complex V) (core : Set V) (src dst : V) :=
  (link D src dst).filter fun tip => tip ∉ ringUp D core

theorem open_iff : tip ∈ openPorts D core src dst ↔ face D src dst tip ∧ tip ∉ ringUp D core := by
  simp [openPorts]

include hl strip span in
theorem Span.rejected (ho : other ∈ core) (fo : face D src other dst)
    (ht : tip ∈ outside D src other dst) (mem : tip ∈ ringUp D core) :
    ∃ alt ∈ core, face D src alt dst ∧ alt ≠ other ∧ Edge D tip alt := by
  obtain ⟨hf,ne,hno⟩ := outside_mem ht
  have eold := (front (turn fo)).flip
  have ed := (front (turn hf)).flip
  have es := (front (edge_symm hf)).flip
  have out : tip ∉ core := by
    intro hin
    exact hno ((projected hl strip.joined strip.tight span.fresh.2 ho hin eold ed.flip).resolve_left ne.symm)
  obtain ⟨alt,ha,ane,ea,ta⟩ := strip.overlap span.fresh ⟨mem,out⟩ ed.flip span.old span.adj.flip es
  have adj := (projected hl strip.joined strip.tight span.fresh.2 span.old ha span.adj.flip ea).resolve_left ane.symm
  exact ⟨_,ha,flag (from_long hl) hl.shell adj ea.flip span.adj,by rintro rfl; exact hno ta.flip,ta⟩

include hl strip span in
theorem Span.four (q : Qualified D) (hi : inner D src dst) (privateDst : ¬Fork D core dst) :
    4 ≤ (openPorts D core src dst).card := by
  obtain ⟨other,ho,fo⟩ := span.back hl strip
  refine (outside_card hl q fo hi).trans (card_le_card ?_)
  intro tip ht
  refine open_iff.mpr ⟨(outside_mem ht).1,?_⟩
  intro mem
  obtain ⟨alt,ha,fa,ne,_⟩ := span.rejected hl strip ho fo ht mem
  exact privateDst ⟨_,span.old,_,ho,_,ha,fo.1,fa.1,ne.symm,span.adj.flip,
    (front (turn fo)).flip,(front (turn fa)).flip⟩

include hl strip span in
theorem Span.three (q : Qualified D) (hi : inner D src dst) :
    3 ≤ (openPorts D core src dst).card := by
  obtain ⟨other,ho,fo⟩ := span.back hl strip
  have enough := outside_card hl q fo hi
  by_cases all : outside D src other dst ⊆ openPorts D core src dst
  · exact le_trans (by decide : 3 ≤ 4) (enough.trans (card_le_card all))
  obtain ⟨point,hp,bad⟩ := not_subset.mp all
  have inside : point ∈ ringUp D core := by
    by_contra hn
    exact bad (open_iff.mpr ⟨(outside_mem hp).1,hn⟩)
  obtain ⟨alt,ha,fa,ne,_⟩ := span.rejected hl strip ho fo hp inside
  let exclude := (third D src dst alt).erase other
  have few : exclude.card ≤ 1 := by
    have ao := (projected hl strip.joined strip.tight span.fresh.2 ha ho
      (front (turn fa)).flip (front (turn fo)).flip).resolve_left ne
    have mem : other ∈ third D src dst alt :=
      mem_third.mpr ⟨front fo,(front (turn fo)).flip,ao⟩
    have bound := third_bound hl q (edge_symm fa)
    unfold exclude
    rw [card_erase_of_mem mem]
    omega
  have sub : outside D src other dst \ exclude ⊆ openPorts D core src dst := by
    intro tip ht
    obtain ⟨good,clear⟩ := mem_sdiff.mp ht
    obtain ⟨hf,diff,_⟩ := outside_mem good
    refine open_iff.mpr ⟨hf,?_⟩
    intro mem
    obtain ⟨mid,hm,fm,ne',et⟩ := span.rejected hl strip ho fo good mem
    have eq := (span.old_pair hl strip ho fo ha fa ne hm (front (turn fm)).flip fm.1.symm).resolve_left ne'
    subst mid
    exact clear (mem_erase.mpr ⟨diff,mem_third.mpr ⟨front (edge_symm hf),front (turn hf),et.flip⟩⟩)
  exact le_trans (by omega) ((le_card_sdiff exclude (outside D src other dst)).trans (card_le_card sub))

include hl strip span in
theorem Span.new_corner (q : Qualified D) (hi : inner D src dst) :
    ∃ point, Span D (ringUp D core) src point ∧ Span D (ringUp D core) dst point ∧
      face D src dst point := by
  obtain ⟨point,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (span.three hl strip q hi))
  obtain ⟨hf,out⟩ := open_iff.mp hp
  exact ⟨point,(span.child hf out).1,(span.child hf out).2,hf⟩

end
end CFMP7.Flow.Wave
