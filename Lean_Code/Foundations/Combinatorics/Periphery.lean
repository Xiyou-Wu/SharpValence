import Lean_Code.Foundations.Combinatorics.Shellable

/-! Every used vertex of a shelled complex still lies on an outer face.
    On a cap the newly created edge can be any edge through the new tip.
    The two-face move creates the previously absent link edge. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V}

def Used (D : Ball.Complex V) (x : V) := ∃ s ∈ D.blocks, x ∈ Set.range s
def Periphery (D : Ball.Complex V) : Prop := ∀ x, Used D x → ∃ y z, outer D x y z

theorem on_fresh {a b : V} (ht : t ∈ E.blocks)
    (fresh : ∀ s ∈ E.blocks, contains s a b → s = t)
    (ha : a ∈ Set.range t) (hb : b ∈ Set.range t)
    {x : V} (hx : x ∈ Set.range t) : ∃ y z, outer E x y z := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hx
  have H : ∀ i j k : Fin 4, ∃ l d, k ≠ l ∧ k ≠ d ∧ l ≠ d ∧
      (i = k ∨ i = l ∨ i = d) ∧ (j = k ∨ j = l ∨ j = d) := by decide
  obtain ⟨l,d,kl,kd,ld,hi,hj⟩ := H i j k
  have inj := E.simple _ ht
  refine ⟨t l,t d,⟨inj.ne kl,inj.ne kd,inj.ne ld,t,ht,⟨⟨k,rfl⟩,⟨l,rfl⟩⟩,⟨d,rfl⟩⟩,
    t,⟨ht,⟨⟨k,rfl⟩,⟨l,rfl⟩⟩,⟨d,rfl⟩⟩,?_⟩
  rintro s ⟨hs,⟨hk,hl⟩,hd⟩
  refine fresh s hs ⟨?_,?_⟩
  · rcases hi with rfl|rfl|rfl <;> assumption
  · rcases hj with rfl|rfl|rfl <;> assumption

theorem periphery_step {a b : V} (old : Periphery D) (hb : E.blocks = insert t D.blocks)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s a b)
    (ha : a ∈ Set.range t) (hd : b ∈ Set.range t) : Periphery E := by
  intro x hx
  by_cases hn : x ∈ Set.range t
  · have hh (s) (hs : s ∈ E.blocks) (hc : contains s a b) : s = t := by
      rw [hb,mem_insert] at hs
      exact hs.resolve_right (fun h => fresh s h hc)
    exact on_fresh (by rw [hb]; simp) hh ha hd hn
  · obtain ⟨s,hs,hx⟩ := hx
    rw [hb,mem_insert] at hs
    have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
    obtain ⟨y,z,⟨xy,xz,yz,_⟩,u,⟨hu,hc,hm⟩,uniq⟩ :=
      old x ⟨s,hs.resolve_left (by rintro rfl; exact hn hx),hx⟩
    refine ⟨y,z,⟨xy,xz,yz,u,sub hu,hc,hm⟩,u,⟨sub hu,hc,hm⟩,?_⟩
    rintro v ⟨hv,he,hf⟩
    rw [hb,mem_insert] at hv
    exact uniq v ⟨hv.resolve_left (by rintro rfl; exact hn he.1),he,hf⟩

theorem Shellable.boundary (h : Shellable D) : Periphery D := by
  induction h with
  | @single D t hb =>
    rintro x ⟨s,hs,hx⟩
    rw [hb,mem_singleton] at hs
    subst s
    exact on_fresh (a := t 0) (b := t 1) (t := t) (by rw [hb]; simp)
      (by intro s hs _; simpa [hb] using hs) ⟨0,rfl⟩ ⟨1,rfl⟩ hx
  | @cap D E t a b c d _ _ fresh hb hr ih =>
    exact periphery_step (a := d) (b := d) ih hb (fun s hs he => fresh s hs he.1)
      (by rw [hr]; simp) (by rw [hr]; simp)
  | @hinge D E t a b c d _ _ _ fresh hb hr _ ih =>
    exact periphery_step ih hb fresh (by rw [hr]; simp) (by rw [hr]; simp)

end CFMP7.Combinatorics

