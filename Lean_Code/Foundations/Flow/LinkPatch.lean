import Lean_Code.Foundations.Flow.LinkCap
import Lean_Code.Foundations.Combinatorics.LongConstruction

namespace CFMP7.Flow.Curvature
open Ball Combinatorics Finset
open scoped Classical
variable {V : Type} {a b c d z x : V} {D E : Ball.Complex V} {t : Tet V}

def Patch (D E : Ball.Complex V) (x a b z : V) : Prop :=
  D.blocks ⊆ E.blocks ∧ sectors E x a b z ∧ ∀ i j, face E x i j →
    face D x i j ∨ (i = a ∨ i = b ∨ i = z) ∧ (j = a ∨ j = b ∨ j = z)

theorem states (ht : t ∈ E.blocks) (hr : Set.range t = {x,a,b,z}) :
    sectors E x a b z := by
  let S : Finset V := {x,a,b,z}
  have eq : S = univ.image t := by
    ext v
    rw [mem_image]
    simp only [mem_univ,true_and]
    change _ ↔ v ∈ Set.range t
    rw [hr]
    simp [S]
  have hc : S.card = 4 := by simp [eq,card_image_of_injective _ (E.simple t ht)]
  have unique {i j k l : V} (h : ({i,j,k,l} : Finset V).card = 4) :
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    have h1 := card_insert_le i ({j,k,l} : Finset V)
    have h2 := card_insert_le j ({k,l} : Finset V)
    have h3 := card_insert_le k ({l} : Finset V)
    rw [card_singleton] at h3
    have hi : i ∉ ({j,k,l} : Finset V) := by
      intro hx
      rw [insert_eq_of_mem hx] at h
      omega
    have hs : 3 ≤ ({j,k,l} : Finset V).card := by omega
    have ht : 2 ≤ ({k,l} : Finset V).card := by omega
    have hj : j ∉ ({k,l} : Finset V) := by
      intro hx
      rw [insert_eq_of_mem hx] at hs
      omega
    have hk : k ∉ ({l} : Finset V) := by
      intro hx
      rw [insert_eq_of_mem hx,card_singleton] at ht
      omega
    simp only [mem_insert,mem_singleton,not_or] at hi hj hk
    exact ⟨hi.1,hi.2.1,hi.2.2,hj.1,hj.2,hk⟩
  have hn := unique (i:=x) (j:=a) (k:=b) (l:=z) hc
  exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2,
    t,ht,by simp [hr]⟩

theorem patch (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {x,a,b,z}) :
    Patch D E x a b z := by
  have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
  refine ⟨sub,states (show t ∈ E.blocks by simp [hb]) hr,?_⟩
  rintro i j ⟨xi,xj,ij,s,hs,hc,hj⟩
  rw [hb,mem_insert] at hs
  rcases hs with rfl|hs
  · right
    have hi := hc.2
    simp [hr,xi.symm] at hi
    simp [hr,xj.symm] at hj
    exact ⟨hi,hj⟩
  exact .inl ⟨xi,xj,ij,s,hs,hc,hj⟩

theorem Patch.cap (h : Patch D E x a b z) (good : Good D x) (old : face D x b z)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s x a) : Good E x :=
  good.cap h.1 h.2.1 h.2.2 old (by simpa only [not_exists,not_and] using fresh)

theorem Patch.simplex (h : Patch D E x a b z) (fresh : ∀ s ∈ D.blocks, x ∉ Set.range s) :
    Good E x := by
  apply Good.simplex h.2.1
  intro i j he
  refine (h.2.2 _ _ he).resolve_left ?_
  rintro ⟨_,_,_,s,hs,hx,_⟩
  exact fresh _ hs hx.1

theorem Good.outside (hb : E.blocks = insert t D.blocks) (good : Good D x)
    (hx : x ∉ Set.range t) : Good E x := by
  have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
  refine Flat.mono good ?_ (sectors.mono sub x)
  rintro i j ⟨xi,xj,ij,s,hs,hc,hj⟩
  rw [hb,mem_insert] at hs
  exact ⟨xi,xj,ij,s,hs.resolve_left (by rintro rfl; exact hx hc.1),hc,hj⟩

theorem Patch.hinge (h : Patch D E x a b z) (good : Good D x)
    (ha : face D x z a) (hb : face D x z b)
    (r : V → ℤ) (hr : ∀ i j, sectors D x z i j → |r i-r j| ≤ 1) (big : 5 ≤ |r a-r b|) :
    Good E x := by
  have t := h.2.1
  refine Flat.triangle good ?_ (sectors.mono h.1 x) t.tip t.2.2.2.2.1 t.2.2.2.2.2.1.symm
    t.2.2.2.1 (edge_symm ha) hb (edge_symm hb) ha r hr big
  intro i j he
  have ne := he.2.2.1
  have rev := edge_symm ha
  have rev' := edge_symm hb
  have hn := h.2.2 i j he
  unfold Join
  grind

end CFMP7.Flow.Curvature
