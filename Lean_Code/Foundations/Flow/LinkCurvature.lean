import Lean_Code.Foundations.Flow.LinkPatch

/-! No curvature hypothesis is put on the intermediate vertex links.
    The input is the actual sequence of long-chain closures and caps. -/
namespace CFMP7.Flow.Curvature
open Ball Combinatorics Finset
open scoped Classical
noncomputable section
variable {V : Type} {a b c d x : V} {D E : Ball.Complex V} {t : Tet V} {k : ℕ}

theorem range_tet (t : Tet V) : Set.range t = {t 0,t 1,t 2,t 3} := by
  ext v
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem single_at (hb : D.blocks = {t}) (hr : Set.range t = {x,a,b,c}) : Good D x := by
  refine Good.simplex (states (show t ∈ D.blocks by simp [hb]) hr) ?_
  rintro i j ⟨xi,xj,_,s,hs,hc,hj⟩
  rw [hb,mem_singleton] at hs
  subst s
  simpa [hr,xi.symm,xj.symm] using And.intro hc.2 hj

theorem single (hb : D.blocks = {t}) (x : V) : Good D x := by
  by_cases hx : x ∈ Set.range t
  · obtain ⟨i,rfl⟩ := hx
    fin_cases i
    · exact single_at hb (range_tet t)
    · apply single_at (a:=t 0) (b:=t 2) (c:=t 3) hb
      rw [range_tet]; ext; simp; tauto
    · apply single_at (a:=t 0) (b:=t 1) (c:=t 3) hb
      rw [range_tet]; ext; simp; tauto
    · apply single_at (a:=t 0) (b:=t 1) (c:=t 2) hb
      rw [range_tet]; ext; simp; tauto
  apply Flat.empty
  rintro i j ⟨_,_,_,s,hs,hc,_⟩
  rw [hb,mem_singleton] at hs
  exact hx (hs ▸ hc.1)

theorem swap (h : face D a b c) : face D b a c := by
  simp only [face,contains,and_assoc,and_comm,and_left_comm,ne_comm] at h ⊢
  exact h

theorem cap (prev : ∀ i, Good D i) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) (x : V) :
    Good E x := by
  by_cases hx : x ∈ Set.range t
  · rw [hr] at hx
    have hh (i : V) (s) (hs : s ∈ D.blocks) : ¬contains s i d := fun h => fresh s hs h.2
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (patch hb (x:=_) (a:=d) (b:=b) (z:=c) (by rw [hr]; ext; simp; tauto)).cap
        (prev _) hf.1 (hh _)
    · exact (patch hb (x:=_) (a:=d) (b:=a) (z:=c) (by rw [hr]; ext; simp; tauto)).cap
        (prev _) (swap hf.1) (hh _)
    · exact (patch hb (x:=_) (a:=d) (b:=a) (z:=b) (by rw [hr]; ext; simp; tauto)).cap
        (prev _) (swap (edge_symm hf.1)) (hh _)
    · exact (patch hb (x:=_) (a:=a) (b:=b) (z:=c) (by rw [hr]; ext; simp; tauto)).simplex fresh
  exact Good.outside hb (prev _) hx

def along (s : Hinge.Chain t k) (v : V) : ℤ :=
  if h : ∃ i, s.path i = v then h.choose.val else 0

theorem along_path (s : Hinge.Chain t k) (i : Fin (k+2)) :
    along s (s.path i) = i.val := by
  have he : ∃ j, s.path j = s.path i := ⟨i,rfl⟩
  rw [along,dif_pos he,s.inj he.choose_spec]

theorem hinge (prev : ∀ i, Good D i) (s : Hinge.Chain t k)
    (chain : ∀ i, ∃ u ∈ D.blocks, Set.range u = Set.range (s.seg i))
    (allSeg : ∀ u ∈ D.blocks, contains u (t 0) (t 1) →
      ∃ i, Set.range u = Set.range (s.seg i))
    (fresh : ∀ u ∈ D.blocks, ¬ contains u (t 2) (t 3))
    (hb : E.blocks = insert t D.blocks) (long : 5 ≤ k) (x : V) : Good E x := by
  have h2 := s.outside chain allSeg 0 (.inl rfl)
  have h3 := s.outside chain allSeg _ (.inr rfl)
  rw [s.left_end] at h2
  rw [s.right_end] at h3
  have hd (i j) (h : sectors D (t 0) (t 1) i j) : |along s i-along s j| ≤ 1 := by
    obtain ⟨_,ai,aj,bi,bj,_,u,hu,ha,hb,hi,hj⟩ := h
    obtain ⟨z,he⟩ := allSeg u hu ⟨ha,hb⟩
    rw [he,s.mem_seg] at hi hj
    simp only [ai.symm,bi.symm,aj.symm,bj.symm,false_or] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp only [along_path,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] <;> rw [abs_le] <;> omega
  have big : 5 ≤ |along s (t 2)-along s (t 3)| := by
    rw [← s.left_end,← s.right_end,along_path,along_path]
    simp only [Fin.val_zero,Fin.val_last,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    exact le_trans (by omega : (5:ℤ) ≤ -(0-((k:ℤ)+1))) (neg_le_abs _)
  by_cases hx : x ∈ Set.range t
  · obtain ⟨i,rfl⟩ := hx
    fin_cases i
    · exact (patch hb (x:=_) (a:=t 2) (b:=t 3) (z:=t 1)
        (by rw [range_tet]; ext; simp; tauto)).hinge (prev _) h2.1 h3.1 _ hd big
    · exact (patch hb (x:=_) (a:=t 2) (b:=t 3) (z:=t 0)
        (by rw [range_tet]; ext; simp; tauto)).hinge (prev _) (swap h2.1) (swap h3.1) _
          (fun i j h => hd i j h.symm) big
    · exact (patch hb (x:=_) (a:=t 3) (b:=t 0) (z:=t 1)
        (by rw [range_tet]; ext; simp; tauto)).cap (prev _) (swap (edge_symm h2.1)) fresh
    · exact (patch hb (x:=_) (a:=t 2) (b:=t 0) (z:=t 1)
        (by rw [range_tet]; ext; simp; tauto)).cap (prev _) (swap (edge_symm h3.1))
          (fun u hu h => fresh _ hu ⟨h.2,h.1⟩)
  exact Good.outside hb (prev _) hx

theorem from_long (h : LongConstruction D) : ∀ x, Good D x := by
  induction h with
  | single hb => exact single hb
  | cap _ hf fresh hb hr ih => exact cap ih hf fresh hb hr
  | hinge _ s chain allSeg fresh hb long ih => exact hinge ih s chain allSeg fresh hb long

end
end CFMP7.Flow.Curvature
