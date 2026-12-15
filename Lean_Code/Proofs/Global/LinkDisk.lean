import Lean_Code.Proofs.Global.LinkAxis

/-! R2 §3. Every vertex of a complex built by genuine caps and hinges
has a triangular disk as its link. -/
noncomputable section
namespace CFMPA.Corner
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Hinge Finset
open scoped Classical
variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t : Tet V} {x : V} {k : ℕ}

omit [Fintype V] in
theorem cycle {a b c : V} (h : outer D a b c) : outer D b c a := by
  obtain ⟨⟨ab,ac,bc,s,hs,⟨sa,sb⟩,sc⟩,r⟩ := h
  refine ⟨⟨bc,ab.symm,ac.symm,s,hs,⟨sb,sc⟩,sa⟩,s,⟨hs,⟨sb,sc⟩,sa⟩,?_⟩
  rintro u ⟨hu,⟨ub,uc⟩,ua⟩
  exact r.unique ⟨hu,⟨ua,ub⟩,uc⟩ ⟨hs,⟨sa,sb⟩,sc⟩

omit [Fintype V] in
theorem use {a b c : V} (h : outer D a b c) : Used D c :=
  let ⟨s,hs,_,hc⟩ := h.1.2.2.2
  ⟨s,hs,hc⟩

omit [Fintype V] in
theorem range4 (t : Tet V) : Set.range t = {t 0,t 1,t 2,t 3} := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (rfl|rfl|rfl|h)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,Eq.symm h⟩

theorem disk (h : Construction D) (hx : Used D x) : Disk D x := by
  induction h generalizing x with
  | @single D t hb =>
    obtain ⟨s,hs,hx⟩ := hx
    rw [hb,mem_singleton] at hs
    subst s
    apply disk_base (D.simple t (by simp [hb])) hx
    ext v
    simp [link,hb]
    exact fun _ => hx
  | @cap D E t a b c d _ hf fresh hb hr ih =>
    by_cases hw : x ∈ Set.range t
    · rw [hr] at hw
      have fr (v : V) (s) (hs : s ∈ D.blocks) : ¬contains s v d := fun he => fresh s hs he.2
      rcases hw with rfl|rfl|rfl|he
      · exact cap (cycle hf) (fr _) hb (by rw [hr]; ext; simp; tauto) (ih (use (cycle hf)))
      · exact cap (cycle (cycle hf)) (fr _) hb (by rw [hr]; ext; simp; tauto)
          (ih (use (cycle (cycle hf))))
      · exact cap hf (fr _) hb hr (ih (use hf))
      · change x = d at he
        subst x
        have hn : link D d = ∅ := by
          ext v
          exact iff_of_false (fun ⟨s,hs,h,_⟩ => fresh s hs h) id
        have hd : d ∈ Set.range t := by rw [hr]; simp
        apply disk_base (E.simple t (by simp [hb])) hd
        rw [ins hb hd,hn,Set.empty_union]
    · unfold Disk
      rw [keep hb hw]
      obtain ⟨s,hs,hx⟩ := hx
      rw [hb,mem_insert] at hs
      exact ih ⟨s,hs.resolve_left (by rintro rfl; contradiction),hx⟩
  | @hinge D E t k _ c chain allSeg fresh hb ih =>
    by_cases hw : x ∈ Set.range t
    · have h2 := c.outside chain allSeg 0 (Or.inl rfl)
      have h3 := c.outside chain allSeg _ (Or.inr rfl)
      rw [c.left_end] at h2
      rw [c.right_end] at h3
      have ht := E.simple t (by simp [hb])
      obtain ⟨i,rfl⟩ := hw
      fin_cases i
      · exact disk_axis c chain allSeg fresh ht (ins hb ⟨0,rfl⟩) (ih (use (cycle h2)))
      · let u : Tet V := ![t 1,t 0,t 2,t 3]
        let r : Chain u k := ⟨c.path,c.inj,c.left_end,c.right_end,
          fun j => (c.away j).symm,c.axis.symm⟩
        have hu : Set.range u = Set.range t := by
          rw [range4 u,range4 t]
          ext i
          simp [u]
          tauto
        have hi : Function.Injective u := by
          have he : u = t ∘ Equiv.swap 0 1 := by funext j; fin_cases j <;> rfl
          rw [he]
          exact ht.comp (Equiv.swap _ _).injective
        have hs (j) : Set.range (r.seg j) = Set.range (c.seg j) := by
          ext i
          rw [r.mem_seg,c.mem_seg]
          exact or_left_comm
        apply disk_axis r (D := D) _ _ fresh hi _ (ih (use (cycle (cycle h2))))
        · intro j
          rw [hs]
          exact chain j
        · intro s hs' hm
          obtain ⟨j,hj⟩ := allSeg s hs' hm.symm
          exact ⟨j,hj.trans (hs _).symm⟩
        · change link E (t 1) = link D (t 1) ∪ triangle u (t 1)
          rw [ins hb ⟨1,rfl⟩]
          simp only [triangle,hu]
      · exact cap h2 fresh hb (range4 t) (ih (use h2))
      · exact cap h3 (fun s hs h => fresh s hs h.symm) hb
          (by rw [range4 t]; ext; simp; tauto) (ih (use h3))
    · unfold Disk
      rw [keep hb hw]
      obtain ⟨s,hs,hx⟩ := hx
      rw [hb,mem_insert] at hs
      exact ih ⟨s,hs.resolve_left (by rintro rfl; contradiction),hx⟩

end CFMPA.Corner
