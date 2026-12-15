import Lean_Code.Foundations.Flow.SingleStepFresh

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {pole src dst mid left right bridge : V}

def bend (D : Ball.Complex V) (pole center left right : V) : ℤ :=
  if left = right then 0 else if Edge D left right ∧ Edge D pole left ∧ Edge D pole right ∧
    Edge D center left ∧ Edge D center right then 1 else
  if ∃ point, Edge D pole point ∧ Edge D center point ∧ Edge D left point ∧ Edge D point right then 2 else 3

theorem bend_gauge (D : Ball.Complex V) (pole : V) : Gauge (bend D pole) := by
  constructor
  · intro center left; simp [bend]
  intro center left mid right
  by_cases eq : left = mid
  · subst mid; simp [bend]
  by_cases eq' : mid = right
  · subst right; simp [bend]
  unfold bend
  rw [if_neg eq,if_neg eq']
  split_ifs <;> first | norm_num; done | skip
  rename_i far one two
  exact (far ⟨mid,one.2.2.1,one.2.2.2.2,one.1,two.1⟩).elim

theorem bend_low (pole center : V) (far : ¬Close D left right) : 2 ≤ bend D pole center left right := by
  unfold bend
  rw [if_neg (show left ≠ right from fun he => far (.inl he)),if_neg (fun he => far (.inr he.1))]
  split <;> norm_num

theorem far_rev (far : ¬Close D left right) : ¬Close D right left := fun near => far near.rev

theorem bend_bound (hl : LongConstruction D) (pole : V) :
    SimpleBound (face D pole) (bend D pole) := by
  apply from_long hl pole _ (bend_gauge _ _)
  rintro center left right ⟨_,pl,pr,cl,cr,lr,block,hb,hp,hc,hl',hr⟩
  have cond : Edge D left right ∧ Edge D pole left ∧ Edge D pole right ∧
      Edge D center left ∧ Edge D center right :=
    ⟨⟨lr,block,hb,hl',hr⟩,⟨pl,block,hb,hp,hl'⟩,⟨pr,block,hb,hp,hr⟩,
      ⟨cl,block,hb,hc,hl'⟩,⟨cr,block,hb,hc,hr⟩⟩
  simp [bend,lr,cond]

theorem hex_bend (hl : LongConstruction D)
    (bl : face D pole bridge left) (ls : face D pole left src) (sm : face D pole src mid)
    (md : face D pole mid dst) (dr : face D pole dst right) (rb : face D pole right bridge)
    (bs : ¬Close D bridge src) (lm : ¬Close D left mid) (sd : ¬Close D src dst)
    (mr : ¬Close D mid right) (db : ¬Close D dst bridge) (rl : ¬Close D right left)
    (bd : bridge ≠ mid) (ld : left ≠ dst) (sr : src ≠ right) :
    ∃ point, Edge D pole point ∧ Edge D left point ∧ Edge D bridge point ∧ Edge D point src := by
  have track := Track.cons (f := bend D pole) bl (.cons ls (.cons sm (.cons md (.cons dr (.cons rb (.nil bl))))))
  have diff {start stop} (far : ¬Close D start stop) : start ≠ stop := fun eq => far (.inl eq)
  have once : [left,src,mid,dst,right,bridge].Nodup := by
    simp [bl.2.2.1.symm,ls.2.2.1,sm.2.2.1,md.2.2.1,dr.2.2.1,rb.2.2.1,
      diff bs |>.symm,diff lm,diff sd,diff mr,diff db,diff rl |>.symm,bd.symm,ld,sr]
  have cost := bend_bound hl pole track once (by simp)
  by_contra hn
  have hi : bend D pole left bridge src = 3 := by
    unfold bend
    rw [if_neg (diff bs),if_neg (fun he => bs (.inr he.1)),if_neg hn]
  norm_num at cost
  linarith only [cost,hi,bend_low pole src lm,bend_low pole mid sd,bend_low pole dst mr,
    bend_low pole right db,bend_low pole bridge rl]

theorem no_two_bends (hl : LongConstruction D) (bl : face D pole left bridge)
    (bs : face D pole left src) (bu : face D pole left mid) (adj : Edge D bridge mid)
    (far : ¬Close D bridge src) (far' : ¬Close D mid src)
    (one : ∃ point, Edge D pole point ∧ Edge D left point ∧ Edge D bridge point ∧ Edge D point src)
    (two : ∃ point, Edge D pole point ∧ Edge D left point ∧ Edge D mid point ∧ Edge D point src) : False := by
  obtain ⟨first,pf,lf,bf,fs⟩ := one
  obtain ⟨second,ps,ls,ms,ss⟩ := two
  have cf := flag (from_long hl) hl.shell (front bl) lf pf
  have cs := flag (from_long hl) hl.shell (front bl) ls ps
  have fm : ¬ Edge D first mid := fun he => no_link_triangle hl bl cf bu bf adj he
  have sb : ¬ Edge D second bridge := fun he => no_link_triangle hl bu cs bl ms adj.flip he
  have sd : first ≠ second := by rintro rfl; exact fm ms.flip
  have mb : mid ≠ first := by rintro rfl; exact far' (.inr fs)
  have be : second ≠ bridge := by rintro rfl; exact far (.inr ss)
  rcases pentagon (from_long hl) hl.shell bf fs ss.flip ms.flip adj.flip
      (fun he => far (.inl he)) sd (fun he => far' (.inl he.symm)) be mb with he|he|he|he|he
  · exact far (.inr he)
  · exact no_link_triangle hl bs cf cs fs.flip ss.flip he
  · exact far' (.inr he.flip)
  · exact sb he
  exact fm he.flip

end
end CFMP7.Flow.Wave
