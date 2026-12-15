import Lean_Code.Foundations.Combinatorics.OrientedConstruction

/-! The sign needed for an attachment is always attainable. The only
choice is whether to exchange the two axis slots of the incoming block. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset Winding
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {k : ℕ}

def transposeAxis (t : Tet V) : Tet V := ![t 1,t 0,t 2,t 3]

theorem range_tuple (t : Tet V) : Set.range t = {t 0,t 1,t 2,t 3} := by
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

theorem range_transpose (t : Tet V) : Set.range (transposeAxis t) = Set.range t := by
  rw [range_tuple,range_tuple t]
  ext z
  simp only [transposeAxis,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

namespace Hinge.Chain
def transpose (c : Chain t k) : Chain (transposeAxis t) k where
  path := c.path
  inj := c.inj
  left_end := c.left_end
  right_end := c.right_end
  away i := (c.away i).symm
  axis := c.axis.symm

theorem range_seg_transpose (c : Chain t k) (i : Fin (k+1)) :
    Set.range (c.transpose.seg i) = Set.range (c.seg i) := by
  have he : c.transpose.seg i = transposeAxis (c.seg i) := by
    funext j
    fin_cases j <;> rfl
  rw [he,range_transpose]
end Hinge.Chain

namespace OrientedConstruction

theorem order (hf : outer D (t 0) (t 1) (t 2)) :
    Opposes D t (t 0) (t 1) (t 2) ∨
    Opposes D (transposeAxis t) (t 1) (t 0) (t 2) := by
  obtain ⟨ab,ac,bc,w,hw,hh,hc⟩ := hf.1
  rcases face_order ab ac bc hh hc with u|u
  · exact .inr (Opposes.first (t:=transposeAxis t) hw u)
  · exact .inl (.first hw u)

variable [Fintype V]

theorem add_cap (old : OrientedConstruction D) (hf : outer D (t 0) (t 1) (t 2))
    (fresh : ∀ s ∈ D.blocks, t 3 ∉ Set.range s) :
    ∃ (E : Ball.Complex V) (w : Tet V), (w = t ∨ w = transposeAxis t) ∧
      E.blocks = insert w D.blocks ∧ OrientedConstruction E := by
  have inj : Function.Injective t := by
    obtain ⟨ab,ac,bc,w,hw,⟨ha,hb⟩,hc⟩ := hf.1
    have nd := fresh w hw
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind
  rcases order hf with h|h
  · obtain ⟨E,hb,_⟩ := old.1.add_cap hf fresh inj (range_tuple _)
    exact ⟨E,t,.inl rfl,hb,old.cap hf fresh hb (range_tuple _) h⟩
  · have inj' : Function.Injective (transposeAxis t) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [transposeAxis,inj.eq_iff] at h ⊢
    have hr := (range_transpose t).trans (range_tuple t)
    obtain ⟨E,hb,_⟩ := old.1.add_cap hf fresh inj' hr
    have op : Opposes D (transposeAxis t) (t 0) (t 1) (t 2) := by
      obtain ⟨w,hw,u|u⟩ := h
      · exact ⟨_,hw,.inr u⟩
      · exact ⟨_,hw,.inl u⟩
    exact ⟨E,_,.inr rfl,hb,old.cap hf fresh hb hr op⟩

theorem add_hinge (old : OrientedConstruction D) (c : Hinge.Chain t k)
    (chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i))
    (allSeg : ∀ s ∈ D.blocks, contains s (t 0) (t 1) →
      ∃ i, Set.range s = Set.range (c.seg i))
    (fresh : ∀ s ∈ D.blocks, ¬ contains s (t 2) (t 3)) (long : 5 ≤ k) :
    ∃ (E : Ball.Complex V) (w : Tet V), (w = t ∨ w = transposeAxis t) ∧
      E.blocks = insert w D.blocks ∧ OrientedConstruction E ∧
      inner E (t 0) (t 1) ∧ valence E (t 0) (t 1) = k+2 := by
  have hc := c.outside chain allSeg 0 (Or.inl rfl)
  rw [c.left_end] at hc
  rcases order hc with h|h
  · obtain ⟨E,hb,_,hi,hv⟩ := old.1.add_hinge c chain allSeg fresh long
    exact ⟨E,t,.inl rfl,hb,old.hinge c chain allSeg fresh hb long h,hi,hv⟩
  have chain' : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.transpose.seg i) := by
    intro i
    rw [c.range_seg_transpose]
    exact chain i
  have allSeg' : ∀ s ∈ D.blocks, contains s ((transposeAxis t) 0) ((transposeAxis t) 1) →
      ∃ i, Set.range s = Set.range (c.transpose.seg i) := by
    intro s hs hh
    obtain ⟨i,hi⟩ := allSeg s hs ⟨hh.2,hh.1⟩
    exact ⟨i,by rw [c.range_seg_transpose,hi]⟩
  obtain ⟨E,hb,_,hi,hv⟩ := old.1.add_hinge c.transpose chain' allSeg' fresh long
  refine ⟨E,_,.inr rfl,hb,old.hinge c.transpose chain' allSeg' fresh hb long h,?_,?_⟩
  · unfold Ball.inner rim outer face contains at hi ⊢
    simp only [transposeAxis,Matrix.cons_val_zero,Matrix.cons_val_one,and_comm,
      and_left_comm,and_assoc,ne_comm] at hi ⊢
    exact hi
  · have eq : valence E (t 0) (t 1) = valence E (t 1) (t 0) := by
      unfold valence
      congr 1
      ext w
      simp [contains,and_comm]
    exact eq.trans hv

end OrientedConstruction
end CFMP7.Combinatorics

