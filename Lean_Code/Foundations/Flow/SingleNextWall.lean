import Lean_Code.Foundations.Flow.SingleNextRing

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset Spokes
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {pole mark back left right tip other : V}
  (hl : LongConstruction D) (qual : Qualified D)

include hl qual in
theorem walls_far (fac : face D pole mark back) (lo : left ∈ outside D pole back mark)
    (ro : right ∈ outside D pole back mark) (lw : Wall D pole back mark left)
    (rw : Wall D pole back mark right) (diff : left ≠ right) :
    ¬Edge D left right ∧ ∀ point ∈ outside D pole back mark, Edge D point left → ¬Edge D point right := by
  obtain ⟨one,ho,ol⟩ := lw
  obtain ⟨two,ht,tr⟩ := rw
  obtain ⟨po,mo,bo⟩ := mem_third.mp ho
  obtain ⟨pt,mt,bt⟩ := mem_third.mp ht
  obtain ⟨fl,lb,bl⟩ := outside_mem lo
  obtain ⟨fr,rb,br⟩ := outside_mem ro
  have pl := front (edge_symm fl)
  have ml := front (turn fl)
  have pr := front (edge_symm fr)
  have mr := front (turn fr)
  have pb := front (edge_symm fac)
  have mb := front (turn fac)
  have ne : one ≠ two := by
    rintro rfl
    have eq := third_unique hl qual (flag (from_long hl) hl.shell (front fac) mo po)
      (mem_third.mpr ⟨pb,mb,bo.flip⟩) (mem_third.mpr ⟨pl,ml,ol⟩) (mem_third.mpr ⟨pr,mr,tr⟩) lb.symm
    exact eq.elim rb diff.symm
  have ot : one ≠ right := by rintro rfl; exact br bo
  have tl : two ≠ left := by rintro rfl; exact bl bt
  constructor
  · intro adj
    apply noClosed hl qual fac {back,one,two,left,right} (by
      have := card_insert_le back ({one,two,left,right} : Finset V)
      have := card_insert_le one ({two,left,right} : Finset V)
      have := card_insert_le two ({left,right} : Finset V)
      have : ({left,right} : Finset V).card ≤ 2 := card_le_two
      omega) (by simp)
    intro point mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,by simp,_,by simp,ne,ho,ht⟩
    · exact ⟨back,by simp,left,by simp,lb.symm,mem_third.mpr ⟨pb,mb,bo.flip⟩,mem_third.mpr ⟨pl,ml,ol⟩⟩
    · exact ⟨back,by simp,right,by simp,rb.symm,mem_third.mpr ⟨pb,mb,bt.flip⟩,mem_third.mpr ⟨pr,mr,tr⟩⟩
    · exact ⟨one,by simp,right,by simp,ot,mem_third.mpr ⟨po,mo,ol.flip⟩,mem_third.mpr ⟨pr,mr,adj⟩⟩
    exact ⟨two,by simp,left,by simp,tl,mem_third.mpr ⟨pt,mt,tr.flip⟩,mem_third.mpr ⟨pl,ml,adj.flip⟩⟩
  intro point op ep eq
  obtain ⟨fp,_,bp⟩ := outside_mem op
  have pp := front (edge_symm fp)
  have mp := front (turn fp)
  have pe : one ≠ point := by rintro rfl; exact bp bo
  have te : two ≠ point := by rintro rfl; exact bp bt
  apply noClosed hl qual fac {back,one,two,left,right,point} (by
    have := card_insert_le back ({one,two,left,right,point} : Finset V)
    have := card_insert_le one ({two,left,right,point} : Finset V)
    have := card_insert_le two ({left,right,point} : Finset V)
    have := card_insert_le left ({right,point} : Finset V)
    have : ({right,point} : Finset V).card ≤ 2 := card_le_two
    omega) (by simp)
  intro test mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨one,by simp,two,by simp,ne,ho,ht⟩
  · exact ⟨back,by simp,left,by simp,lb.symm,mem_third.mpr ⟨pb,mb,bo.flip⟩,mem_third.mpr ⟨pl,ml,ol⟩⟩
  · exact ⟨back,by simp,right,by simp,rb.symm,mem_third.mpr ⟨pb,mb,bt.flip⟩,mem_third.mpr ⟨pr,mr,tr⟩⟩
  · exact ⟨one,by simp,point,by simp,pe,mem_third.mpr ⟨po,mo,ol.flip⟩,mem_third.mpr ⟨pp,mp,ep.flip⟩⟩
  · exact ⟨two,by simp,point,by simp,te,mem_third.mpr ⟨pt,mt,tr.flip⟩,mem_third.mpr ⟨pp,mp,eq.flip⟩⟩
  exact ⟨left,by simp,right,by simp,diff,mem_third.mpr ⟨pl,ml,ep⟩,mem_third.mpr ⟨pr,mr,eq⟩⟩

variable {src dst : V} {marks : Fin 7 → V} {pick : I → Fin 4 → V}

def Solid (D : Ball.Complex V) (src dst : V) (marks : Fin 7 → V) (pick : I → Fin 4 → V) :=
  ∀ idx ∈ activeSpokes D src dst marks, ∀ pos, ¬pos < 2 →
    Wall D (root src dst idx.2) (root dst src idx.2) (marks idx.1) (pick idx pos)

include hl qual in
theorem solid_start [DecidableEq V] (inj : Function.Injective marks) (faces : ∀ idx, face D src dst (marks idx)) :
    ∃ pick, Start D src dst marks pick ∧ Solid D src dst marks pick := by
  have havePicks (idx : I) : ∃ select, idx ∈ activeSpokes D src dst marks →
      Options D (root src dst idx.2) (root dst src idx.2) (marks idx.1) select ∧
      ∀ pos, ¬pos < 2 → Wall D (root src dst idx.2) (root dst src idx.2) (marks idx.1) (select pos) := by
    by_cases active : idx ∈ activeSpokes D src dst marks
    · have act := (mem_filter.mp active).2
      have hi : inner D (root src dst idx.2) (marks idx.1) := by
        unfold left right at act
        unfold root
        split_ifs at act ⊢
        · exact act
        exact inner_swap act
      obtain ⟨select,ok⟩ := solid_options hl qual (arm_face faces idx) hi
      exact ⟨select,fun _ => ok⟩
    exact ⟨fun _ => src,fun mem => (active mem).elim⟩
  choose select good using havePicks
  have arms : Arms D src dst marks select := fun idx mem => (good idx mem).1
  exact ⟨select,⟨inj,faces,arms,arms.layout hl inj faces⟩,fun idx mem => (good idx mem).2⟩

end
end CFMP7.Flow.Wave
