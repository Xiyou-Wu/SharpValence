import Lean_Code.Foundations.Combinatorics.Cap

/-! A one-face attachment in the actual barycentric body. The ambient
    vertex type includes future vertices, which are still assigned zero. -/
noncomputable section
namespace CFMP7.Combinatorics.Cap
open Ball Finset
open scoped Classical
variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t u : Tet V} (c : Cap V)

theorem free_body (ht : t ∈ D.blocks) (hr : Set.range t = insert c.a (c.s : Set V))
    (fresh : ∀ s ∈ D.blocks, c.b ∉ Set.range s)
    (uniq : ∀ s ∈ D.blocks, (c.s : Set V) ⊆ Set.range s → s = t) :
    c.Free (body D) := by
  have hb (v) (hv : v ∈ body D) : v c.b = 0 := by
    obtain ⟨_,_,s,hs,hh⟩ := hv
    by_contra he
    exact fresh s hs (hh _ he)
  refine ⟨fun _ h => h.1,hb,?_,?_⟩
  · intro v hv
    refine ⟨hv.1.1,hv.1.2.1,t,ht,?_⟩
    intro i hi
    rw [hr]
    by_contra he
    have h := not_or.mp (show ¬(i = c.a ∨ i ∈ c.s) from he)
    exact hi (hv.1.2.2 i h.2 h.1 (by rintro rfl; exact hi hv.2))
  · intro v hv hd
    refine ⟨⟨hv.1,hv.2.1,?_⟩,hb _ hv⟩
    obtain ⟨s,hs,hv'⟩ := hv.2.2
    have e := uniq _ hs (fun i hi => hv' i (lt_of_lt_of_le hd (c.depth_le v hi)).ne')
    intro i hi ha _
    by_contra hn
    have h := hv' i hn
    rw [e,hr] at h
    exact hi (Or.resolve_left h ha)

theorem body_eq (blocks : E.blocks = insert u D.blocks)
    (hu : Set.range u = insert c.b (c.s : Set V)) : body E = body D ∪ c.newCell := by
  ext v
  constructor
  · rintro ⟨hv,h1,t,ht,h⟩
    rw [blocks,mem_insert] at ht
    rcases ht with rfl|ht
    · right
      refine ⟨⟨hv,h1,?_⟩,?_⟩
      · intro i hi _ hb
        by_contra hn
        have h' := h _ hn
        rw [hu] at h'
        exact hi (Or.resolve_left h' hb)
      · by_contra hn
        have h' := h _ hn
        rw [hu] at h'
        exact c.na (Or.resolve_left h' c.ne)
    · exact Or.inl ⟨hv,h1,t,ht,h⟩
  · rintro (⟨hv,h1,t,ht,h⟩|h)
    · exact ⟨hv,h1,t,blocks.symm ▸ mem_insert_of_mem ht,h⟩
    · refine ⟨h.1.1,h.1.2.1,u,by rw [blocks]; exact mem_insert_self _ _,?_⟩
      intro i hi
      rw [hu]
      by_contra he
      have hh := not_or.mp (show ¬(i = c.b ∨ i ∈ c.s) from he)
      exact hi (h.1.2.2 i hh.2 (by rintro rfl; exact hi h.2) hh.1)

theorem body_homeomorph {x y z : V}
    (hs : (c.s : Set V) = {x,y,z}) (ho : outer D x y z)
    (ht : t ∈ D.blocks) (hr : Set.range t = insert c.a (c.s : Set V))
    (fresh : ∀ s ∈ D.blocks, c.b ∉ Set.range s)
    (blocks : E.blocks = insert u D.blocks) (hu : Set.range u = insert c.b (c.s : Set V)) :
    Nonempty (↥(body D) ≃ₜ ↥(body E)) := by
  have uniq (s) (h : s ∈ D.blocks) (hh : (c.s : Set V) ⊆ Set.range s) : s = t := by
    rw [hs] at hh
    rw [hs] at hr
    exact ho.2.unique ⟨h,⟨hh (by simp),hh (by simp)⟩,hh (by simp)⟩
      ⟨ht,⟨by rw [hr]; simp,by rw [hr]; simp⟩,by rw [hr]; simp⟩
  rw [c.body_eq blocks hu]
  exact ⟨c.attach (c.free_body ht hr fresh uniq)⟩

theorem preserves_ball {x y z : V}
    (hs : (c.s : Set V) = {x,y,z}) (ho : outer D x y z)
    (ht : t ∈ D.blocks) (hr : Set.range t = insert c.a (c.s : Set V))
    (fresh : ∀ s ∈ D.blocks, c.b ∉ Set.range s)
    (blocks : E.blocks = insert u D.blocks) (hu : Set.range u = insert c.b (c.s : Set V))
    (ball : Nonempty (↥(body D) ≃ₜ ↥(Metric.closedBall (0 : V3) 1))) :
    Nonempty (↥(body E) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) := by
  obtain ⟨e⟩ := c.body_homeomorph hs ho ht hr fresh blocks hu
  exact ⟨e.symm.trans ball.some⟩

end CFMP7.Combinatorics.Cap

