import Lean_Code.Foundations.Winding.ShellExact

/-! Connectivity within a vertex star across the two elementary steps. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t w : Tet V} {x y z a b c d : V}

def Coherent (D : Ball.Complex V) : Prop :=
  ∀ t ∈ D.blocks, ∀ w ∈ D.blocks, t ≠ w → ∀ x y z,
    oriented t x y z → ¬oriented w x y z

theorem Adj.symm (h : Adj D x t w) : Adj D x w t := by
  obtain ⟨ht,hw,y,z,h₁,h₂⟩ := h
  exact ⟨hw,ht,z,y,rotate h₂,rotate (rotate h₁)⟩

theorem reach_symm (h : Relation.ReflTransGen (Adj D x) t w) :
    Relation.ReflTransGen (Adj D x) w t := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

theorem reach_up (hs : D.blocks ⊆ E.blocks) (h : Relation.ReflTransGen (Adj D x) t w) :
    Relation.ReflTransGen (Adj E x) t w := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hs h.1,hs h.2.1,h.2.2⟩

theorem adj_triple (hc : Coherent E) (ht : t ∈ E.blocks) (hw : w ∈ E.blocks) (n : t ≠ w)
    (ht' : Triple t x y z) (hw' : Triple w x y z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Adj E x t w := by
  rcases face_order xy xz yz ht'.1 ht'.2 with h|h <;>
    rcases face_order xy xz yz hw'.1 hw'.2 with g|g
  · exact (hc t ht w hw n _ _ _ h g).elim
  · exact ⟨ht,hw,y,z,h,g⟩
  · exact ⟨ht,hw,z,y,rotate h,rotate (rotate g)⟩
  · exact (hc t ht w hw n _ _ _ h g).elim

theorem join_face (s : Step D E t a b c d) (hc : Coherent E)
    {r : V} (hr : face D a b r) (ht : Triple t a b r)
    (hx : x = a ∨ x = b ∨ x = r) :
    ∃ w ∈ D.blocks, x ∈ Set.range w ∧ Adj E x t w := by
  obtain ⟨ab,ar,br,w,hw,⟨wa,wb⟩,wr⟩ := hr
  have hn := ne_of_mem_of_not_mem hw s.fresh
  have htm : t ∈ E.blocks := by rw [s.blocks]; exact mem_insert_self _ _
  obtain ⟨⟨ta,tb⟩,tr⟩ := ht
  rcases hx with e|e|e <;> subst x
  · exact ⟨_,hw,wa,adj_triple hc htm (s.sub hw) hn.symm
      ⟨⟨ta,tb⟩,tr⟩ ⟨⟨wa,wb⟩,wr⟩ ab ar br⟩
  · exact ⟨_,hw,wb,adj_triple hc htm (s.sub hw) hn.symm
      ⟨⟨tb,tr⟩,ta⟩ ⟨⟨wb,wr⟩,wa⟩ br ab.symm ar.symm⟩
  · exact ⟨_,hw,wr,adj_triple hc htm (s.sub hw) hn.symm
      ⟨⟨tr,ta⟩,tb⟩ ⟨⟨wr,wa⟩,wb⟩ ar.symm br.symm ab⟩

theorem Step.paths (s : Step D E t a b c d)
    (hc : Coherent E) (hp : StarPaths D)
    (extra : face D a b d ∨ ∀ w ∈ D.blocks, d ∉ Set.range w) : StarPaths E := by
  have join (x w) (hw : w ∈ D.blocks) (hx : x ∈ Set.range t) (hx' : x ∈ Set.range w) :
      Relation.ReflTransGen (Adj E x) t w := by
    have old : ∃ w ∈ D.blocks, x ∈ Set.range w ∧ Adj E x t w := by
      rw [s.loc] at hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      by_cases h : x = d
      · have ho := extra.resolve_right (fun h' => h' _ hw (h ▸ hx'))
        exact join_face s hc ho (by unfold Triple contains; rw [s.loc]; simp) (.inr (.inr h))
      exact join_face s hc s.old.1 (by unfold Triple contains; rw [s.loc]; simp) (by tauto)
    obtain ⟨k,hk,hxk,hadj⟩ := old
    exact (reach_up s.sub (hp x k w hk hw hxk hx')).head hadj
  intro x r w hr hw hx hy
  rw [s.blocks,mem_insert] at hr hw
  rcases hr with rfl|hr <;> rcases hw with rfl|hw
  · exact .refl
  · exact join _ _ hw hx hy
  · exact reach_symm (join _ _ hr hy hx)
  · exact reach_up s.sub (hp _ _ _ hr hw hx hy)

theorem star_paths (hs : Shellable D) (hc : Coherent D) : StarPaths D := by
  have down {D E : Ball.Complex V} {t : Tet V} (hb : E.blocks = insert t D.blocks)
      (h : Coherent E) : Coherent D := by
    have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
    exact fun r hr w hw => h r (sub hr) w (sub hw)
  induction hs with
  | @single D t hb =>
    intro x r w hr hw _ _
    rw [hb,mem_singleton] at hr hw
    rw [hr,hw]
  | cap _ ho fresh hb hr ih =>
    exact (Step.cap ho fresh hb hr).paths hc (ih (down hb hc)) (.inr fresh)
  | hinge _ ho hd fresh hb hr seal' ih =>
    exact (Step.hinge ho hd fresh hb hr seal').paths hc (ih (down hb hc)) (.inl hd.1)

theorem injection_shellable [Fintype V] {v : Tet V} (hq : Qualified D)
    (hs : Shellable D) (hi : Ball.inner D (v 0) (v 1)) : BoundaryInjection D v := by
  obtain ⟨r,hr,hc⟩ := hi.2.1
  exact injection hq (star_paths hs hq.2.2.1) (exact_shellable hq hs) hr hc

end CFMP7.Winding.Relative
