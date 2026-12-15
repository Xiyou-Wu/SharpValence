import Lean_Code.Foundations.Combinatorics.Collar

/-! R1 §1. A private vertex meets at most two new tetrahedra. Each
    endpoint of a gap meets only one tetrahedron in that gap. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball AxisPath Finset
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {a b x y v : V} {L : List V} {T : Set V}

namespace AxisPath

theorem piece_member (h : T ∈ pieces a b x y L) (hv : v ∈ T) :
    v = a ∨ v = b ∨ v = x ∨ v = y ∨ v ∈ L := by
  induction L generalizing y with
  | nil =>
    rw [pieces,Set.mem_singleton_iff] at h
    rw [h] at hv
    simpa using hv
  | cons z L ih =>
    rw [pieces,Set.mem_insert_iff] at h
    rcases h with rfl|h
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      simp only [List.mem_cons]
      tauto
    · have := ih h
      simp only [List.mem_cons]
      tauto

theorem at_head (va : v ≠ a) (vb : v ≠ b) (vx : v ≠ x) (no : v ∉ L) :
    ∃ S : Set V, ∀ T ∈ pieces a b x v L, v ∈ T → T = S := by
  cases L with
  | nil => exact ⟨{a,b,x,v},fun T h _ => h⟩
  | cons z L =>
    simp only [List.mem_cons,not_or] at no
    refine ⟨{a,b,v,z},fun T h hv => ?_⟩
    rw [pieces,Set.mem_insert_iff] at h
    exact h.resolve_right fun h => by
      have := piece_member h hv
      tauto

theorem at_end (va : v ≠ a) (vb : v ≠ b) (vy : v ≠ y) (no : v ∉ L) :
    ∃ S : Set V, ∀ T ∈ pieces a b v y L, v ∈ T → T = S := by
  induction L generalizing y with
  | nil => exact ⟨{a,b,v,y},fun T h _ => h⟩
  | cons z L ih =>
    simp only [List.mem_cons,not_or] at no
    obtain ⟨S,hS⟩ := ih no.1 no.2
    refine ⟨S,fun T h hv => ?_⟩
    rw [pieces,Set.mem_insert_iff] at h
    rcases h with rfl|h
    · simp [va,vb,vy,no.1] at hv
    exact hS T h hv

theorem at_private (va : v ≠ a) (vb : v ≠ b) (vx : v ≠ x) (vy : v ≠ y)
    (nd : L.Nodup) (inL : v ∈ L) :
    ∃ S U : Set V, ∀ T ∈ pieces a b x y L, v ∈ T → T = S ∨ T = U := by
  induction L generalizing y with
  | nil => simp at inL
  | cons z L ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inL with e|h
    · subst z
      obtain ⟨S,hS⟩ := at_head va vb vx hz
      refine ⟨{a,b,y,v},S,fun T ht hv => ?_⟩
      rw [pieces,Set.mem_insert_iff] at ht
      exact ht.imp_right fun h => hS T h hv
    · have vz : v ≠ z := fun e => hz (e ▸ h)
      obtain ⟨S,U,hSU⟩ := ih vz hn h
      refine ⟨S,U,fun T ht hv => ?_⟩
      rw [pieces,Set.mem_insert_iff] at ht
      rcases ht with rfl|ht
      · simp [va,vb,vy,vz] at hv
      exact hSU T ht hv

end AxisPath

namespace Collar
variable (s : Collar D F I) {i : I} {f : F}

theorem old_in_cell (h : T ∈ s.cells i) (ho : Used D v) (hv : v ∈ T) :
    v = s.a i ∨ v = s.b i :=
  Gaps.new_only (O := {u | Used D u}) (s.r.fresh _) (s.r.fresh _)
    (fun u hu => s.fresh i u hu) h ho hv

theorem private_only (hE : s.Done E) (hv : v ∈ s.L i) {t : Tet V}
    (ht : t ∈ E.blocks) (hm : v ∈ Set.range t) : Set.range t ∈ s.cells i := by
  have hn := s.fresh i _ hv
  have ha := s.apart i _ hv
  rcases hE.blocks _ ht with ho|⟨j,hj⟩|⟨j,hj⟩
  · exact (hn ⟨_,ho,hm⟩).elim
  · rw [hj,s.r.mem_cap] at hm
    exact (hm.elim (fun h => hn (s.r.used h)) (ha j)).elim
  · have a : v ≠ s.a j := fun e => hn (e.symm ▸ (s.p j).existing.1)
    have b : v ≠ s.b j := fun e => hn (e.symm ▸ (s.p j).existing.2.1)
    have h := ((((piece_member hj hm).resolve_left a).resolve_left b).resolve_left (ha _)).resolve_left (ha _)
    rwa [s.separate _ _ v hv h]

theorem valence_bound {A B C : Set V}
    (h : ∀ t ∈ E.blocks, contains t x y → Set.range t = A ∨ Set.range t = B ∨ Set.range t = C) :
    valence E x y ≤ 3 := by
  let R := E.blocks.filter (fun t => contains t x y)
  have he : Set.InjOn (fun t => Set.range t) (↑R : Set (Tet V)) := by
    intro t ht u hu
    exact E.once t (mem_filter.mp ht).1 u (mem_filter.mp hu).1
  have hm : R.image Set.range ⊆ {A,B,C} := by
    intro S hS
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hS
    simp only [mem_insert,mem_singleton]
    exact h _ (mem_filter.mp ht).1 (mem_filter.mp ht).2
  change R.card ≤ 3
  rw [← card_image_of_injOn he]
  exact (card_le_card hm).trans ((card_insert_le _ _).trans
    (by have := card_insert_le B ({C} : Finset (Set V)); rw [card_singleton] at this;omega))

theorem private_short (hE : s.Done E) (hv : v ∈ s.L i) (y : V) :
    valence E v y ≤ 3 := by
  have hn := s.fresh i _ hv
  have ha := s.apart i _ hv
  have a : v ≠ s.a i := fun e => hn (e.symm ▸ (s.p i).existing.1)
  have b : v ≠ s.b i := fun e => hn (e.symm ▸ (s.p i).existing.2.1)
  obtain ⟨S,U,h⟩ := at_private a b (ha (s.f i)) (ha (s.g i)) (s.distinct i) hv
  exact valence_bound (A := S) (B := U) (C := U) (fun t ht hc =>
    (h _ (s.private_only hE hv ht hc.1) hc.1).imp_right Or.inl)

end Collar
end CFMP7.Combinatorics
