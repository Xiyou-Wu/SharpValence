import Lean_Code.Foundations.Combinatorics.LinkChain
import Lean_Code.Foundations.Combinatorics.Shellable

/-! R1 §1. The end triangles of a genuine link chain are boundary
triangles, and joining the last pair of endpoints seals the old axis. -/
noncomputable section
namespace CFMP7.Combinatorics.Hinge.Chain
open Ball Finset
open scoped Classical
variable {V : Type} {t : Tet V} {k : ℕ} (c : Chain t k)
  {D E : Ball.Complex V}

theorem mem_seg (i : Fin (k+1)) (v : V) :
    v ∈ Set.range (c.seg i) ↔
      v = t 0 ∨ v = t 1 ∨ v = c.path i.castSucc ∨ v = c.path i.succ := by
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [seg]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem mem_path (i : Fin (k+1)) (j : Fin (k+2)) :
    c.path j ∈ Set.range (c.seg i) ↔ j = i.castSucc ∨ j = i.succ := by
  rw [c.mem_seg]
  simp [(c.away j).1,(c.away j).2,c.inj.eq_iff]

theorem seg_inj {i j : Fin (k+1)} (he : Set.range (c.seg i) = Set.range (c.seg j)) :
    i = j := by
  have ha := (c.mem_path j i.castSucc).mp
    (he ▸ (c.mem_path i i.castSucc).mpr (Or.inl rfl))
  have hb := (c.mem_path i j.castSucc).mp
    (he.symm ▸ (c.mem_path j j.castSucc).mpr (Or.inl rfl))
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at ha hb ⊢
  omega

variable (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks)

include chain allSeg in
theorem outside (j : Fin (k+2)) (hj : j = 0 ∨ j = Fin.last (k+1)) :
    outer D (t 0) (t 1) (c.path j) := by
  have H : ∃! i : Fin (k+1), j = i.castSucc ∨ j = i.succ := by
    rcases hj with rfl|rfl
    · exact ⟨0,Or.inl rfl,fun _ hh => by simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.val_zero] at hh ⊢; omega⟩
    · exact ⟨Fin.last k,Or.inr rfl,fun _ hh => by simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,Fin.val_last] at hh ⊢; omega⟩
  obtain ⟨i,hi,hu⟩ := H
  obtain ⟨s,hs,hr⟩ := chain i
  have hc : contains s (t 0) (t 1) := by
    rw [contains,hr]
    exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  have hm : c.path j ∈ Set.range s := by rw [hr,c.mem_path]; exact hi
  refine ⟨⟨c.axis,(c.away j).1.symm,(c.away j).2.symm,s,hs,hc,hm⟩,
    s,⟨hs,hc,hm⟩,?_⟩
  rintro z ⟨hz,he,hj'⟩
  obtain ⟨l,hl⟩ := allSeg _ hz he
  rw [hl,c.mem_path] at hj'
  rw [hu l hj'] at hl
  exact D.once _ hz _ hs (hl.trans hr.symm)

include chain allSeg fresh hb in
theorem closes : inner E (t 0) (t 1) := by
  have ht : t ∈ E.blocks := by rw [hb]; simp
  have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
  refine ⟨c.axis,⟨t,ht,⟨0,rfl⟩,⟨1,rfl⟩⟩,?_⟩
  rintro ⟨v,⟨_,h0,h1,_⟩,s,⟨hs,hc,hm⟩,hu⟩
  have hn : v ∉ Set.range t := by
    rintro ⟨i,rfl⟩
    have H (v) (hf : outer D (t 0) (t 1) v) (hv : v ∈ Set.range t)
        (eq : v = t i) : False := by
      obtain ⟨u,h,ha,hh⟩ := hf.1.2.2.2
      have he := (hu u ⟨sub h,ha,eq ▸ hh⟩).trans
        (hu t ⟨ht,⟨⟨0,rfl⟩,⟨1,rfl⟩⟩,eq ▸ hv⟩).symm
      rw [he] at h
      exact fresh t h ⟨⟨2,rfl⟩,⟨3,rfl⟩⟩
    fin_cases i
    · exact h0 rfl
    · exact h1 rfl
    · exact H _ (c.outside chain allSeg 0 (Or.inl rfl)) ⟨2,c.left_end.symm⟩ c.left_end
    · exact H _ (c.outside chain allSeg _ (Or.inr rfl)) ⟨3,c.right_end.symm⟩ c.right_end
  rw [hb,mem_insert] at hs
  obtain ⟨i,hi⟩ := allSeg s (hs.resolve_left (by rintro rfl; exact hn hm)) hc
  rw [hi,c.mem_seg] at hm
  obtain ⟨j,rfl⟩ : ∃ j, c.path j = v := by
    rcases hm with he|he|he|he
    · exact (h0 he.symm).elim
    · exact (h1 he.symm).elim
    · exact ⟨_,he.symm⟩
    · exact ⟨_,he.symm⟩
  have first : j ≠ 0 := by rintro rfl; exact hn ⟨2,c.left_end.symm⟩
  have last : j ≠ Fin.last (k+1) := by rintro rfl; exact hn ⟨3,c.right_end.symm⟩
  have only (l : Fin (k+1)) (h : j = l.castSucc ∨ j = l.succ) : l = i := by
    obtain ⟨u,h,uEq⟩ := chain l
    have hu' := hu u ⟨sub h,by rw [contains,uEq]; exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩,
      by rw [uEq,c.mem_path]; assumption⟩
    rw [hu',hi] at uEq
    exact c.seg_inj uEq.symm
  simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last] at first last
  have hl := only ⟨j.val,by omega⟩ (Or.inl rfl)
  have hr := only ⟨j.val-1,by omega⟩ (Or.inr (by
    apply Fin.ext
    change j.val = j.val-1+1
    omega))
  have he : j.val = j.val-1 := congrArg Fin.val (hl.trans hr.symm)
  omega

include chain allSeg fresh hb in
theorem shell (prev : Shellable D) : Shellable E := by
  have hc := c.outside chain allSeg 0 (Or.inl rfl)
  have hd := c.outside chain allSeg _ (Or.inr rfl)
  rw [c.left_end] at hc
  rw [c.right_end] at hd
  refine .hinge prev hc hd fresh hb ?_ (c.closes chain allSeg fresh hb)
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

end CFMP7.Combinatorics.Hinge.Chain

