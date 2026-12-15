import Lean_Code.Foundations.Combinatorics.BuildStep

/-! R1 §1. Grow a fan one sector at a time. A fresh tip extends the
    actual complete local list and leaves a new gap with unused edge. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Hinge Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {a b x y z : V} {k : ℕ}

structure AxisPath (D : Ball.Complex V) (a b x y : V) (k : ℕ) where
  c : Chain ![a,b,x,y] k
  chain : ∀ i, ∃ s ∈ D.blocks, Set.range s = Set.range (c.seg i)
  allSeg : ∀ s ∈ D.blocks, contains s a b → ∃ i, Set.range s = Set.range (c.seg i)

namespace AxisPath
variable (p : AxisPath D a b x y k)

include p

theorem left : outer D a b x := by
  have H := p.c.outside p.chain p.allSeg 0 (Or.inl rfl)
  rw [p.c.left_end] at H
  exact H

theorem right : outer D a b y := by
  have H := p.c.outside p.chain p.allSeg _ (Or.inr rfl)
  rw [p.c.right_end] at H
  exact H

theorem apart : x ≠ y := by
  have hx : p.c.path 0 = x := p.c.left_end
  have hy : p.c.path (Fin.last (k+1)) = y := p.c.right_end
  intro h
  have hh := p.c.inj (hx.trans (h.trans hy.symm))
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at hh
  omega

theorem used (i : Fin (k+2)) : Used D (p.c.path i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · obtain ⟨s,hs,hh⟩ := p.chain (Fin.last k)
    exact ⟨s,hs,by rw [hh]; exact ⟨3,rfl⟩⟩
  · obtain ⟨s,hs,hh⟩ := p.chain j
    exact ⟨s,hs,by rw [hh]; exact ⟨2,rfl⟩⟩

variable (fresh : ∀ s ∈ D.blocks, z ∉ Set.range s)
include fresh in
theorem avoids (i : Fin (k+2)) : p.c.path i ≠ z := by
  obtain ⟨s,hs,h⟩ := p.used i
  exact fun e => fresh s hs (e ▸ h)

include fresh

theorem new_ne : a ≠ z ∧ b ≠ z ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨s,hs,⟨ha,hb⟩,hy⟩ := p.right.1.2.2.2
  have he : p.c.path 0 = x := p.c.left_end
  exact ⟨fun h => fresh s hs (h ▸ ha),fun h => fresh s hs (h ▸ hb),
    fun h => fresh s hs (h ▸ hy),he ▸ p.avoids fresh 0⟩

def longer (fresh : ∀ s ∈ D.blocks, z ∉ Set.range s) : Chain ![a,b,x,z] (k+1) where
  path := Fin.snoc p.c.path z
  inj := by
    intro i j
    refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun v => ?_) j
    · exact fun _ => rfl
    · rw [Fin.snoc_last,Fin.snoc_castSucc]
      exact fun h => (p.avoids fresh _ h.symm).elim
    · rw [Fin.snoc_last,Fin.snoc_castSucc]
      exact fun h => (p.avoids fresh _ h).elim
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact fun h => congrArg Fin.castSucc (p.c.inj h)
  left_end := by
    rw [show (0 : Fin (k+3)) = Fin.castSucc 0 from rfl,Fin.snoc_castSucc]
    exact p.c.left_end
  right_end := Fin.snoc_last _ _
  away i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact ⟨(p.new_ne fresh).1.symm,(p.new_ne fresh).2.1.symm⟩
    · rw [Fin.snoc_castSucc]
      exact p.c.away j
  axis := p.c.axis

theorem kept (i : Fin (k+1)) :
    (p.longer fresh).seg i.castSucc = p.c.seg i := by
  have he : i.castSucc.succ = i.succ.castSucc := rfl
  unfold Chain.seg longer
  simp only [he,Fin.snoc_castSucc]
  rfl

theorem last :
    (p.longer fresh).seg (Fin.last (k+1)) = ![a,b,y,z] := by
  have he : (Fin.last (k+1)).succ = Fin.last (k+2) := rfl
  unfold Chain.seg longer
  simp only [he,Fin.snoc_castSucc,Fin.snoc_last,p.c.right_end]
  rfl


def advance (fresh : ∀ s ∈ D.blocks, z ∉ Set.range s)
    (hb : E.blocks = insert ![a,b,y,z] D.blocks) : AxisPath E a b x z (k+1) where
  c := p.longer fresh
  chain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨_,by rw [hb]; exact mem_insert_self _ _,by rw [p.last fresh]⟩
    · obtain ⟨s,hs,hh⟩ := p.chain j
      exact ⟨s,by rw [hb]; exact mem_insert_of_mem hs,by rw [p.kept]; exact hh⟩
  allSeg := by
    intro s hs hc
    rw [hb,mem_insert] at hs
    rcases hs with rfl|hs
    · exact ⟨Fin.last _,by rw [p.last fresh]⟩
    · obtain ⟨i,hi⟩ := p.allSeg _ hs hc
      exact ⟨i.castSucc,by rw [p.kept]; exact hi⟩

theorem new_simple : Function.Injective ![a,b,y,z] := by
  obtain ⟨az,bz,yz,_⟩ := p.new_ne fresh
  obtain ⟨ab,ay,by',_⟩ := p.right.1
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind

theorem unused (hb : E.blocks = insert ![a,b,y,z] D.blocks) :
    ∀ s ∈ E.blocks, ¬ contains s x z := by
  intro s hs hc
  rw [hb,mem_insert] at hs
  rcases hs with rfl|hs
  · obtain ⟨i,hi⟩ := hc.1
    have h := p.left.1
    fin_cases i
    · exact h.2.1 hi
    · exact h.2.2.1 hi
    · exact p.apart hi.symm
    · exact (p.new_ne fresh).2.2.2 hi.symm
  · exact fresh _ hs hc.2

omit p fresh in
theorem block_range (a b y z : V) :
    Set.range ![a,b,y,z] = {a,b,y,z} := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

end AxisPath
end CFMP7.Combinatorics

