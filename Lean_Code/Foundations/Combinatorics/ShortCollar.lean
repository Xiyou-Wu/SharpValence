import Lean_Code.Foundations.Combinatorics.TipDegree
import Lean_Code.Foundations.Combinatorics.ShellPath

/-! R1 §1. The next front is again short. Thus the generation rule
    with one or more private vertices per axis applies indefinitely. -/
noncomputable section
namespace CFMP7.Combinatorics.Collar
open Ball AxisPath Winding.Relative
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {x y : V}
variable (s : Collar D F I)

theorem old_rim (h : s.Done E) (ho : rim E x y) (hx : Used D x) (hy : Used D y) :
    rim D x y := by
  obtain ⟨z,⟨ne,hxz,hyz,_⟩,t,⟨ht,⟨ha,hb⟩,hc⟩,hu⟩ := ho
  rcases h.blocks _ ht with hd|⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨z,⟨ne,hxz,hyz,t,hd,⟨ha,hb⟩,hc⟩,t,⟨hd,⟨ha,hb⟩,hc⟩,
      fun u hz => hu u ⟨h.sub hz.1,hz.2⟩⟩
  · rw [hi] at ha hb
    exact outer_edge (s.r.face i) ne (s.r.old_in_cap hx ha) (s.r.old_in_cap hy hb)
  · exact outer_edge (s.p i).left ne ((s.old_in_cell hi hx ha).imp_right Or.inl)
      ((s.old_in_cell hi hy hb).imp_right Or.inl)

theorem no_old (hf : s.Full) (h : s.Done E) (ho : rim E x y) (hx : Used D x) (hy : Used D y) :
    False := by
  obtain ⟨i,hi⟩ := hf _ _ (s.old_rim h ho hx hy)
  have he := (h.filled i).1
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he.2.2 ho
  · obtain ⟨z,hz⟩ := ho
    exact he.2.2 (outer_edge hz he.1 (by tauto) (by tauto))

theorem reverse : valence D x y = valence D y x := by
  unfold valence
  congr 1
  ext t
  simp only [Finset.mem_filter,contains,and_comm]

theorem valence_le (hf : s.Full) (h : s.Done E) (ho : rim E x y) :
    valence E x y ≤ 3 := by
  obtain ⟨z,hz⟩ := ho
  obtain ⟨ne,_,_,t,ht,⟨ha,hb⟩,_⟩ := hz.1
  rcases (h.used x).mp ⟨_,ht,ha⟩ with hx|⟨j,rfl⟩|⟨i,hi⟩
  · rcases (h.used y).mp ⟨_,ht,hb⟩ with hy|⟨j,rfl⟩|⟨i,hi⟩
    · exact (s.no_old hf h ⟨z,hz⟩ hx hy).elim
    · rw [reverse]
      exact s.tip_short h j hx
    · rw [reverse]
      exact s.private_short h hi _
  · rcases (h.used y).mp ⟨_,ht,hb⟩ with hy|⟨k,rfl⟩|⟨i,hi⟩
    · exact s.tip_short h j hy
    · exact (ne (congrArg s.r.d (s.unique_tip h ht ha hb))).elim
    · rw [reverse]
      exact s.private_short h hi _
  exact s.private_short h hi _

theorem next_short (hf : s.Full) (h : s.Done E) :
    ∀ a b, rim E a b → ∃ x y k, k ≤ 2 ∧ Nonempty (AxisPath E a b x y k) := by
  intro a b ho
  obtain ⟨x,y,k,⟨p⟩⟩ := h.long.shell.path _ _ ho
  have he : valence E a b = k+1 := p.c.degree p.chain p.allSeg
  have hu := s.valence_le hf h ho
  exact ⟨x,y,k,by omega,⟨p⟩⟩

end CFMP7.Combinatorics.Collar
