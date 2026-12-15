import Lean_Code.Foundations.Flow.SingleNextSeed
import Lean_Code.Foundations.Winding.EdgeConnected

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {pole mark back left right tip other : V}
  (hl : LongConstruction D) (qual : Qualified D)

include hl qual in
theorem third_unique (faceAt : face D pole mark back) (ha : left ∈ third D pole mark back)
    (hb : right ∈ third D pole mark back) (hc : tip ∈ third D pole mark back)
    (ne : left ≠ right) : tip = left ∨ tip = right := by
  have few := third_bound hl qual faceAt
  have eq : ({left,right} : Finset V) = third D pole mark back :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,ha,hb]) (by simpa [ne] using few)
  rw [← eq] at hc
  simpa using hc

include hl in
theorem two_outer (fac : face D pole mark tip) (ha : left ∈ third D pole mark tip)
    (hb : right ∈ third D pole mark tip) (ne : left ≠ right) : ¬outer D pole mark tip := by
  intro outerAt
  obtain ⟨block,⟨mem,inc,inside⟩,unique⟩ := outerAt.2
  have present {point} (hp : point ∈ third D pole mark tip) : point ∈ Set.range block := by
    obtain ⟨pa,ma,ta⟩ := mem_third.mp hp
    obtain ⟨_,_,_,_,_,_,cell,hc,cp,cm,ct,ca⟩ := clique (from_long hl) hl.shell
      (front fac) (front (edge_symm fac)) pa (front (turn fac)) ma ta
    exact unique cell ⟨hc,⟨cp,cm⟩,ct⟩ ▸ ca
  have hr := present hb
  obtain ⟨pa,ma,ta⟩ := mem_third.mp ha
  obtain ⟨pb,mb,tb⟩ := mem_third.mp hb
  rw [exact_range (D.simple _ mem) inc.1 inc.2 inside (present ha) fac.1 fac.2.1 pa.1
    fac.2.2.1 ma.1 ta.1] at hr
  simp [pb.1.symm,mb.1.symm,tb.1.symm,ne.symm] at hr

include hl qual in
theorem noClosed (fac : face D pole mark back) (zone : Finset V) (small : zone.card ≤ 6)
    (start : back ∈ zone) (closed : ∀ point ∈ zone, ∃ left ∈ zone, ∃ right ∈ zone,
      left ≠ right ∧ left ∈ third D pole mark point ∧ right ∈ third D pole mark point) : False := by
  have all : link D pole mark ⊆ zone := by
    intro point hp
    refine Winding.Puncture.connected qual fac (mem_link.mp hp) (· ∈ zone) start ?_
    intro block hb inc src hs sp sm dst hd dp dm old
    by_cases same : src = dst
    · exact same ▸ old
    obtain ⟨left,ha,right,hr,ne,ea,er⟩ := closed _ old
    have now : dst ∈ third D pole mark src := mem_third.mpr
      ⟨⟨dp.symm,block,hb,inc.1,hd⟩,⟨dm.symm,block,hb,inc.2,hd⟩,⟨same,block,hb,hs,hd⟩⟩
    have fs : face D pole mark src := ⟨fac.1,sp.symm,sm.symm,block,hb,inc,hs⟩
    rcases third_unique hl qual fs ea er now ne with rfl|rfl <;> assumption
  have hi : inner D pole mark := by
    refine ⟨fac.1,(front fac).2,?_⟩
    rintro ⟨point,ho⟩
    obtain ⟨_,_,_,_,ne,ha,hb⟩ := closed _ (all (mem_link.mpr ho.1))
    exact two_outer hl ho.1 ha hb ne ho
  exact (by decide : ¬7 ≤ 6) ((hl.high _ _ hi).trans ((valence_le_link qual hi.1).trans ((card_le_card all).trans small)))

theorem third_other (fac : face D pole mark tip) (hi : inner D pole mark) (avoid : V) :
    ∃ point ∈ third D pole mark tip, point ≠ avoid := by
  by_contra! hn
  have fixed (block) (mem : block ∈ D.blocks) (inc : contains block pole mark) (ht : tip ∈ Set.range block) :
      Set.range block = {pole,mark,tip,avoid} := by
    have big : (univ.image block).card = 4 := by simp [card_image_of_injective _ (D.simple _ mem)]
    have small : ({pole,mark,tip} : Finset V).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) _)
    obtain ⟨point,hp,out⟩ := not_subset.mp (show ¬univ.image block ⊆ ({pole,mark,tip} : Finset V) from
      fun hs => by have := card_le_card hs; omega)
    have inside : point ∈ Set.range block := by simpa [Set.mem_range] using hp
    simp only [mem_insert,mem_singleton,not_or] at out
    change point ≠ pole ∧ point ≠ mark ∧ point ≠ tip at out
    have ht' : point ∈ third D pole mark tip := mem_third.mpr
      ⟨⟨out.1.symm,block,mem,inc.1,inside⟩,⟨out.2.1.symm,block,mem,inc.2,inside⟩,
        ⟨out.2.2.symm,block,mem,ht,inside⟩⟩
    rw [← hn point ht']
    exact exact_range (D.simple _ mem) inc.1 inc.2 ht inside fac.1 fac.2.1 out.1.symm
      fac.2.2.1 out.2.1.symm out.2.2.symm
  obtain ⟨block,hb,inc,ht⟩ := fac.2.2.2
  refine hi.2.2 ⟨tip,fac,block,⟨hb,inc,ht⟩,?_⟩
  rintro cell ⟨hc,ic,tc⟩
  exact D.once _ hc _ hb ((fixed _ hc ic tc).trans (fixed _ hb inc ht).symm)

def Wall (D : Ball.Complex V) (pole back mark tip : V) :=
  ∃ wing ∈ third D pole mark back, Edge D wing tip

include hl in
theorem wall_for (fac : face D pole mark back) (hi : inner D pole mark)
    (ha : left ∈ third D pole mark back) :
    ∃ point ∈ outside D pole back mark, Edge D left point := by
  obtain ⟨pa,ma,ba⟩ := mem_third.mp ha
  have fa := flag (from_long hl) hl.shell (front fac) ma pa
  obtain ⟨point,hp,ne⟩ := third_other fa hi back
  obtain ⟨pp,mp,ap⟩ := mem_third.mp hp
  have fp := flag (from_long hl) hl.shell (front fac) mp pp
  exact ⟨point,mem_sdiff.mpr ⟨mem_link.mpr fp,fun bad => no_link_triangle hl fac fa fp ba
    (mem_third.mp ((mem_insert.mp bad).resolve_left ne)).2.1 ap⟩,ap⟩

include hl qual in
theorem solid_options (fac : face D pole back mark) (hi : inner D pole mark) :
    ∃ choose, Options D pole back mark choose ∧ ∀ slot, ¬slot < 2 → Wall D pole back mark (choose slot) := by
  have fb := edge_symm fac
  obtain ⟨left,ha,_⟩ := third_other fb hi back
  obtain ⟨right,hb,ne⟩ := third_other fb hi left
  obtain ⟨one,ho,eo⟩ := wall_for hl fb hi ha
  obtain ⟨two,ht,et⟩ := wall_for hl fb hi hb
  have wo : Wall D pole back mark one := ⟨_,ha,eo⟩
  have wt : Wall D pole back mark two := ⟨_,hb,et⟩
  have diff : one ≠ two := by
    rintro rfl
    obtain ⟨pa,ma,ba⟩ := mem_third.mp ha
    obtain ⟨pb,mb,bb⟩ := mem_third.mp hb
    exact (square (from_long hl) hl.shell ba eo et.flip bb.flip (outside_mem ho).2.1.symm ne.symm).elim
      (outside_mem ho).2.2 (no_link_triangle hl fb (flag (from_long hl) hl.shell (front fb) ma pa)
        (flag (from_long hl) hl.shell (front fb) mb pb) ba bb)
  have rival {point} (op : point ∈ outside D pole back mark) (wall : Wall D pole back mark point) :
      point ∈ rivals D pole back mark := by
    obtain ⟨wing,hw,ew⟩ := wall
    obtain ⟨pw,mw,bw⟩ := mem_third.mp hw
    obtain ⟨fp,away,_⟩ := outside_mem op
    exact mem_biUnion.mpr ⟨wing,mem_third.mpr ⟨pw,bw,mw⟩,mem_erase.mpr ⟨away,
      mem_third.mpr ⟨front (edge_symm fp),front (turn fp),ew⟩⟩⟩
  have enough := outside_card hl qual fac hi
  have few := rivals_card hl qual fac
  obtain ⟨priv,inj,good⟩ := link_embedding (n := 2) (outside D pole back mark \ rivals D pole back mark)
    (le_trans (by omega) (le_card_sdiff _ _))
  have no (idx) := (mem_sdiff.mp (good idx)).2
  have no1 (idx) : priv idx ≠ one := fun eq => no idx (eq.symm ▸ rival ho wo)
  have no2 (idx) : priv idx ≠ two := fun eq => no idx (eq.symm ▸ rival ht wt)
  refine ⟨![priv 0,priv 1,one,two],⟨?_,?_⟩,?_⟩
  · intro idx key
    fin_cases idx <;> fin_cases key <;> simp [no1,no2,(no1 _).symm,(no2 _).symm,inj.eq_iff,diff,diff.symm]
  · intro slot
    fin_cases slot
    · exact ⟨(mem_sdiff.mp (good 0)).1,fun bad => (no 0 bad).elim⟩
    · exact ⟨(mem_sdiff.mp (good 1)).1,fun bad => (no 1 bad).elim⟩
    · exact ⟨ho,fun _ => .inl rfl⟩
    exact ⟨ht,fun _ => .inr rfl⟩
  intro slot bound
  fin_cases slot
  · exact (bound (by decide)).elim
  · exact (bound (by decide)).elim
  · exact wo
  exact wt

end
end CFMP7.Flow.Wave
