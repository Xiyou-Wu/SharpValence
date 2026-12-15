import Lean_Code.Foundations.Combinatorics.FanFill

/-! R1 §1. After adding all face tips, complete all old edge gaps in
    any order. Shared face tips are allowed. A new sector cannot change
    the current link on any other old edge. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball AxisPath Finset
open scoped Classical
variable {V I : Type} {D E : Ball.Complex V}

/-- An indexed family of old boundary edges after the two adjacent face
    tips have been added. Its ambient type already includes the private
    vertices, unused in D. -/
structure Gaps (D : Ball.Complex V) (I : Type) where
  old : Set V
  a : I → V
  b : I → V
  x : I → V
  y : I → V
  k : I → ℕ
  p : ∀ i, AxisPath D (a i) (b i) (x i) (y i) (k i)
  left : ∀ i, a i ∈ old
  right : ∀ i, b i ∈ old
  tips : ∀ i, x i ∉ old ∧ y i ∉ old
  once : ∀ i j, ((a i = a j ∧ b i = b j) ∨ (a i = b j ∧ b i = a j)) → i = j
  L : I → List V
  fresh : ∀ i u, u ∈ L i → ¬ Used D u ∧ u ∉ old
  separate : ∀ i j u, u ∈ L i → u ∈ L j → i = j
  distinct : ∀ i, (L i).Nodup
  positive : ∀ i, L i ≠ []
  long : ∀ i, 5 ≤ k i + (L i).length

namespace Gaps
variable (s : Gaps D I)

def cells (i : I) := pieces (s.a i) (s.b i) (s.x i) (s.y i) (s.L i)
def degree (i : I) := s.k i + (s.L i).length + 2

theorem new_only {a b x y : V} {O : Set V} {L : List V} (hx : x ∉ O)
    (hy : y ∉ O) (ho : ∀ u ∈ L, u ∉ O) {t : Set V} (ht : t ∈ pieces a b x y L)
    {u : V} (hu : u ∈ O) (h : u ∈ t) : u = a ∨ u = b := by
  induction L generalizing y with
  | nil =>
    simp only [pieces,Set.mem_singleton_iff] at ht
    rw [ht] at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    grind
  | cons z L ih =>
    have hz := ho z List.mem_cons_self
    rw [pieces,Set.mem_insert_iff] at ht
    rcases ht with e|ht
    · rw [e] at h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      grind
    · exact ih hz (fun u h => ho u (List.mem_cons_of_mem _ h)) ht

theorem unique_axis {i j : I} {t : Tet V} (ht : Set.range t ∈ s.cells j)
    (hc : contains t (s.a i) (s.b i)) : i = j := by
  have ha := new_only (s.tips j).1 (s.tips j).2 (fun u h => (s.fresh j u h).2)
    ht (s.left i) hc.1
  have hb := new_only (s.tips j).1 (s.tips j).2 (fun u h => (s.fresh j u h).2)
    ht (s.right i) hc.2
  have ne := (s.p i).left.1.1
  apply s.once
  grind

/-- If a block in an enlarged complex has old support it is actually
    the old block. -/
theorem previous {F : Ball.Complex V} {t : Tet V} (sub : E.blocks ⊆ F.blocks)
    (ht : t ∈ F.blocks) (h : Set.range t ∈ supports E) : t ∈ E.blocks := by
  obtain ⟨⟨u,hu⟩,he⟩ := h
  exact F.once _ (sub hu) _ ht he ▸ hu

theorem untouched {S : Finset I}
    (cells : ∀ t ∈ E.blocks, t ∈ D.blocks ∨ ∃ j ∈ S, Set.range t ∈ s.cells j)
    {i : I} (hi : i ∉ S) {t : Tet V} (ht : t ∈ E.blocks)
    (hc : contains t (s.a i) (s.b i)) : t ∈ D.blocks := by
  rcases cells t ht with h|⟨j,hj,h⟩
  · exact h
  · exact (hi ((s.unique_axis h hc).symm ▸ hj)).elim

def pending {S : Finset I} (sub : D.blocks ⊆ E.blocks)
    (cells : ∀ t ∈ E.blocks, t ∈ D.blocks ∨ ∃ j ∈ S, Set.range t ∈ s.cells j)
    {i : I} (hi : i ∉ S) :
    AxisPath E (s.a i) (s.b i) (s.x i) (s.y i) (s.k i) where
  c := (s.p i).c
  chain j := by
    obtain ⟨t,ht,he⟩ := (s.p i).chain j
    exact ⟨t,sub ht,he⟩
  allSeg t ht hc := (s.p i).allSeg _ (s.untouched cells hi ht hc) hc

theorem preserve {x y : V} (sub : D.blocks ⊆ E.blocks)
    (same : ∀ t ∈ E.blocks, contains t x y → t ∈ D.blocks) (h : inner D x y) :
    inner E x y ∧ valence E x y = valence D x y := by
  obtain ⟨ne,⟨t,ht,hc⟩,hn⟩ := h
  constructor
  · refine ⟨ne,⟨t,sub ht,hc⟩,?_⟩
    rintro ⟨z,⟨_,xz,yz,_⟩,u,⟨hu,hh,hz⟩,uniq⟩
    have hu' := same _ hu hh
    exact hn ⟨z,⟨ne,xz,yz,u,hu',hh,hz⟩,u,⟨hu',hh,hz⟩,
      fun v hv => uniq v ⟨sub hv.1,hv.2⟩⟩
  · unfold valence
    congr 1
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨same _ h.1 h.2,h.2⟩,fun h => ⟨sub h.1,h.2⟩⟩

structure Done (S : Finset I) (E : Ball.Complex V) : Prop where
  oriented : OrientedConstruction E
  long : LongConstruction E
  sub : D.blocks ⊆ E.blocks
  blocks : ∀ t ∈ E.blocks, t ∈ D.blocks ∨ ∃ j ∈ S, Set.range t ∈ s.cells j
  used : ∀ v, Used E v ↔ Used D v ∨ ∃ j ∈ S, v ∈ s.L j
  filled : ∀ j ∈ S, inner E (s.a j) (s.b j) ∧ valence E (s.a j) (s.b j) = s.degree j

  trace : Added (fun a b n => ∃ j, a = s.a j ∧ b = s.b j ∧ n = s.degree j) D E

variable [Fintype V]

theorem finish (h : OrientedConstruction D) (sh : LongConstruction D) (S : Finset I) :
    ∃ E, s.Done S E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,h,sh,Subset.rfl,fun _ ht => Or.inl ht,by simp,by simp,.refl⟩
  | @insert i S hi ih =>
    obtain ⟨E,he⟩ := ih
    let p := s.pending he.sub he.blocks hi
    have fresh (v) (hv : v ∈ s.L i) : ¬ Used E v := by
      rw [he.used]
      rintro (ho|⟨j,hj,h⟩)
      · exact (s.fresh i v hv).1 ho
      · exact hi ((s.separate _ _ v hv h).symm ▸ hj)
    obtain ⟨F,hF,shF,sub,hb,hu,hx,hd,htrace⟩ := p.fill_trace he.oriented he.long (s.L i) fresh
      (s.distinct i) (s.long i) (fun h => (s.positive i h).elim)
    have sides (t) (ht : t ∈ F.blocks) : t ∈ E.blocks ∨ Set.range t ∈ s.cells i := by
      have hh : Set.range t ∈ supports F := ⟨⟨t,ht⟩,rfl⟩
      rw [hb] at hh
      exact Or.imp (previous sub ht) id hh
    refine ⟨F,hF,shF,Subset.trans he.sub sub,?_,?_,?_,
      he.trace.join htrace (fun _ _ _ h => ⟨i,h⟩)⟩
    · intro t ht
      rcases sides _ ht with ht|ht
      · rcases he.blocks _ ht with ht|⟨j,hj,hj'⟩
        · exact Or.inl ht
        · exact Or.inr ⟨j,mem_insert_of_mem hj,hj'⟩
      · exact Or.inr ⟨i,mem_insert_self _ _,ht⟩
    · intro v
      rw [hu,he.used]
      simp only [exists_mem_insert]
      rw [or_assoc,@or_comm (∃ j ∈ S, v ∈ s.L j) (v ∈ s.L i)]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨hx,hd⟩
      · obtain ⟨hij,hval⟩ := he.filled j hj
        have hp := preserve sub (fun t ht hc => (sides _ ht).resolve_right
          (fun hm => hi (s.unique_axis hm hc ▸ hj))) hij
        exact ⟨hp.1,hp.2.trans hval⟩

end Gaps
end CFMP7.Combinatorics

