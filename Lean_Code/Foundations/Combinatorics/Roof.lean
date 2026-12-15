import Lean_Code.Foundations.Combinatorics.Gaps

/-! R1 §1. Attach all face tips independently. If a previously attached
cap contained another old face, its three old vertices would already
contain that face, contradicting uniqueness of the face index. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball AxisPath Finset
open scoped Classical
variable {V F : Type} {D E : Ball.Complex V}

structure Roof (D : Ball.Complex V) (F : Type) where
  a : F → V
  b : F → V
  c : F → V
  d : F → V
  face : ∀ i, outer D (a i) (b i) (c i)
  once : ∀ i j, ({a i,b i,c i} : Set V) ⊆ {a j,b j,c j} → i = j
  injective : Function.Injective d
  fresh : ∀ i, ¬ Used D (d i)

namespace Roof
variable (r : Roof D F)

def base (i : F) : Set V := {r.a i,r.b i,r.c i}
def cap (i : F) : Set V := {r.a i,r.b i,r.c i,r.d i}

theorem mem_cap (i : F) (x : V) : x ∈ r.cap i ↔ x ∈ r.base i ∨ x = r.d i := by
  simp only [base,cap,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem used {i : F} {x} (hx : x ∈ r.base i) : Used D x := by
  obtain ⟨s,hs,⟨ha,hb⟩,hc⟩ := (r.face i).1.2.2.2
  refine ⟨s,hs,?_⟩
  rcases hx with rfl|rfl|rfl <;> assumption

theorem old_in_cap {i : F} {x} (hx : Used D x) (h : x ∈ r.cap i) : x ∈ r.base i :=
  ((r.mem_cap i x).mp h).resolve_right (fun e => r.fresh i (e ▸ hx))

structure Done (S : Finset F) (E : Ball.Complex V) : Prop where
  oriented : OrientedConstruction E
  long : LongConstruction E
  sub : D.blocks ⊆ E.blocks
  blocks : ∀ t ∈ E.blocks, t ∈ D.blocks ∨ ∃ j ∈ S, Set.range t = r.cap j
  has : ∀ i ∈ S, ∃ t ∈ E.blocks, Set.range t = r.cap i
  used : ∀ v, Used E v ↔ Used D v ∨ ∃ j ∈ S, v = r.d j


  trace : Added (fun _ _ _ => False) D E

theorem pending {S : Finset F} (h : r.Done S E) {i : F} (hi : i ∉ S) :
    outer E (r.a i) (r.b i) (r.c i) := by
  obtain ⟨⟨hab,hac,hbc,_⟩,t,⟨ht,hc,hz⟩,uniq⟩ := r.face i
  refine ⟨⟨hab,hac,hbc,t,h.sub ht,hc,hz⟩,t,⟨h.sub ht,hc,hz⟩,?_⟩
  rintro u ⟨hu,⟨ha,hb⟩,hz'⟩
  rcases h.blocks u hu with ho|⟨j,hj,hj'⟩
  · exact uniq _ ⟨ho,⟨ha,hb⟩,hz'⟩
  rw [hj'] at ha hb hz'
  exfalso
  apply hi
  suffices i = j by rwa [this]
  apply r.once
  intro v hv
  apply r.old_in_cap (r.used (i := i) hv)
  rcases hv with rfl|rfl|rfl <;> assumption

variable [Fintype V]

theorem finish (h : OrientedConstruction D) (sh : LongConstruction D) (S : Finset F) :
    ∃ E, r.Done S E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,h,sh,Subset.rfl,fun _ ht => Or.inl ht,by simp,by simp,.refl⟩
  | @insert i S hi ih =>
    obtain ⟨E,he⟩ := ih
    have hf := r.pending he hi
    have fresh : ∀ s ∈ E.blocks, r.d i ∉ Set.range s := by
      intro s hs hm
      rcases (he.used _).mp ⟨s,hs,hm⟩ with ho|⟨j,hj,hij⟩
      · exact r.fresh i ho
      · exact hi ((r.injective hij).symm ▸ hj)
    obtain ⟨G,w,hw,hb,hG⟩ := he.oriented.add_cap (t := ![r.a i,r.b i,r.c i,r.d i]) hf fresh
    have loc : Set.range w = r.cap i := by
      rcases hw with rfl|rfl
      · exact block_range _ _ _ _
      · rw [range_transpose];exact block_range _ _ _ _
    have sub : E.blocks ⊆ G.blocks := by rw [hb];exact subset_insert _ _
    refine ⟨G,hG,.cap he.long hf fresh hb loc,Subset.trans he.sub sub,?_,?_,?_,
      he.trace.cap hf fresh hb loc⟩
    · intro t ht
      rw [hb,mem_insert] at ht
      rcases ht with rfl|ht
      · exact Or.inr ⟨i,mem_insert_self _ _,loc⟩
      rcases he.blocks _ ht with ht|⟨j,hj,hj'⟩
      · exact Or.inl ht
      exact Or.inr ⟨j,mem_insert_of_mem hj,hj'⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨w,by rw [hb];exact mem_insert_self _ _,loc⟩
      obtain ⟨t,ht,ht'⟩ := he.has _ hj
      exact ⟨t,sub ht,ht'⟩
    · intro v
      rw [used_insert hb,he.used,loc,r.mem_cap,exists_mem_insert]
      have hv : v ∈ r.base i → Used D v := r.used
      constructor
      · rintro ((ho|ho)|ho|ho)
        · exact Or.inl ho
        · exact Or.inr (Or.inr ho)
        · exact Or.inl (hv ho)
        exact Or.inr (Or.inl ho)
      · rintro (ho|ho|ho)
        · exact Or.inl (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        exact Or.inl (Or.inr ho)

end Roof
end CFMP7.Combinatorics
