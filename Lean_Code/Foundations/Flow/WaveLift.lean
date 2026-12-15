import Lean_Code.Foundations.Flow.WaveTransport

/-! No external covering-space or simplicial approximation theorem is
    needed. Transport a specified point over a shelling using the
    common corner of each attaching patch. -/
namespace CFMP7.Flow.Wave
open Ball Combinatorics Finset
open scoped Classical
noncomputable section
variable {V : Type} {D E F : Ball.Complex V} {n : ℕ} {a b o i j : V}
  {t : Tet V} {p q : Point V}

def jump (D : Ball.Complex V) (o : V) (p : Point V) (a : V) :=
  if h : ∃ q, Hop D o p q ∧ label q = a then h.choose else p

theorem jump_spec (hl : Local D) (hp : Alive D o p) (e : Edge D (label p) a) :
    Hop D o p (jump D o p a) ∧ label (jump D o p a) = a := by
  have hh : ∃ q, Hop D o p q ∧ label q = a := hl.covers hp e
  rw [jump,dif_pos hh]
  exact hh.choose_spec

theorem jump_self (hl : Local D) (he : label p = a) : jump D o p a = p := by
  unfold jump
  split
  next h =>
    obtain ⟨q,hq,e⟩ := h
    exact ((hq.edge hl).1 (he.trans e.symm)).elim
  rfl

theorem jump_eq (hl : Local D) (h : Hop D o p q) (e : label q = a) :
    jump D o p a = q :=
  let r := jump_spec hl h.flip.alive (e ▸ h.edge hl)
  r.1.unique hl h (r.2.trans e.symm)

def BlockOK (D : Ball.Complex V) (o : V) (g : V → Point V) (t : Tet V) : Prop :=
  (∀ i ∈ Set.range t, Alive D o (g i) ∧ label (g i) = i) ∧
  ∀ i ∈ Set.range t, ∀ j ∈ Set.range t, i ≠ j → Hop D o (g i) (g j)

theorem jump_block (hl : Local D) (hp : Alive D o p)
    (ht : t ∈ D.blocks) (ha : label p ∈ Set.range t) :
    BlockOK D o (jump D o p) t := by
  have hh (i : V) (hi : i ∈ Set.range t) (hn : label p ≠ i) :=
    jump_spec hl hp (show Edge D (label p) i from ⟨hn,t,ht,ha,hi⟩)
  constructor
  · intro i hi
    by_cases hn : label p = i
    · rw [jump_self hl hn]; exact ⟨hp,hn⟩
    exact ⟨(hh i hi hn).1.alive,(hh i hi hn).2⟩
  intro i hi j hj ne
  by_cases hn : label p = i
  · rw [jump_self hl hn]
    exact (hh j hj (hn ▸ ne)).1
  by_cases hm : label p = j
  · rw [jump_self hl hm]
    exact (hh i hi hn).1.flip
  apply (hh i hi hn).1.corner hl (hh j hj hm).1
  rw [(hh i hi hn).2,(hh j hj hm).2]
  exact ⟨hn,hm,ne,t,ht,⟨ha,hi⟩,hj⟩

def Lifts (D E : Ball.Complex V) (o : V) :=
  ∀ a, Used E a → ∀ p : Point V, Alive D o p → label p = a →
    ∃ g : V → Point V, g a = p ∧ ∀ t ∈ E.blocks, BlockOK D o g t

theorem Lifts.extend (hl : Local D) (prev : Lifts D E o) (sub : F.blocks ⊆ D.blocks)
    (hb : F.blocks = insert t E.blocks) (ar : a ∈ Set.range t) (used : Used E a)
    (edges : ∀ i ∈ Set.range t, Used E i → a ≠ i → Edge E a i) :
    Lifts D F o := by
  intro x hx p hp he
  have ht : t ∈ D.blocks := sub (by simp [hb])
  have hg : ∃ g : V → Point V, (∀ s ∈ E.blocks, BlockOK D o g s) ∧
      (Used E x → g x = p) ∧ (¬Used E x → jump D o (g a) x = p) := by
    by_cases hu : Used E x
    · obtain ⟨g,hg,h⟩ := prev x hu p hp he
      exact ⟨g,h,fun _ => hg,fun hn => (hn hu).elim⟩
    have xr : x ∈ Set.range t := by
      obtain ⟨s,hs,hr⟩ := hx
      rw [hb,mem_insert] at hs
      rcases hs with rfl|hs
      · exact hr
      exact (hu ⟨s,hs,hr⟩).elim
    have xn : x ≠ a := by rintro rfl; exact hu used
    have ep : Edge D (label p) a := by rw [he]; exact ⟨xn,t,ht,xr,ar⟩
    obtain ⟨hq,eq⟩ := jump_spec hl hp ep
    obtain ⟨g,hg,h⟩ := prev a used _ hq.alive eq
    exact ⟨g,h,fun h => (hu h).elim,fun _ => by rw [hg]; exact jump_eq hl hq.flip he⟩
  obtain ⟨g,old,gx,jx⟩ := hg
  obtain ⟨s,hs,sa⟩ := used
  obtain ⟨ga,eq⟩ := (old s hs).1 _ sa
  let f i := if Used E i then g i else jump D o (g a) i
  have fg (i : V) (h : Used E i) : f i = g i := if_pos h
  have fj (i : V) (h : i ∈ Set.range t) : f i = jump D o (g a) i := by
    unfold f
    split
    next hi =>
      by_cases ne : a = i
      · subst i; exact (jump_self hl eq).symm
      obtain ⟨_,u,hu,ua,ui⟩ := edges i h hi ne
      exact (jump_eq hl ((old _ hu).2 _ ua _ ui ne) ((old _ hu).1 _ ui).2).symm
    rfl
  refine ⟨f,by unfold f; split; exact gx ‹_›; exact jx ‹_›,?_⟩
  intro v hv
  rw [hb,mem_insert] at hv
  rcases hv with rfl|hv
  · have hh := jump_block hl ga ht (by rw [eq]; exact ar)
    constructor
    · intro i hi; rw [fj i hi]; exact hh.1 i hi
    intro i hi j hj ne; rw [fj i hi,fj j hj]; exact hh.2 i hi j hj ne
  have ff (i : V) (hi : i ∈ Set.range v) := fg i ⟨v,hv,hi⟩
  constructor
  · intro i hi; rw [ff i hi]; exact (old _ hv).1 i hi
  intro i hi j hj ne; rw [ff i hi,ff j hj]; exact (old _ hv).2 i hi j hj ne

end
end CFMP7.Flow.Wave
