import Lean_Code.Foundations.Flow.SingleNextWall

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset Spokes Frame.Menu
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {src dst base tip other pole back mark alt : V}
  {marks : Fin 7 → V} {pick : I → Fin 4 → V} (hl : LongConstruction D) (qual : Qualified D)

abbrev band (D : Ball.Complex V) (src dst : V) := ringUp D {src,dst}

structure Site (D : Ball.Complex V) (src dst pole back mark tip : V) : Prop where
  axis : (src = pole ∧ dst = back) ∨ (src = back ∧ dst = pole)
  fac : face D pole back mark
  side : tip ∈ outside D pole back mark

namespace Site
variable (site : Site D src dst pole back mark tip)

include site in
theorem bandEq : band D src dst = hub D pole back := by
  rcases site.axis with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ring_axis (front site.fac)
  unfold band
  rw [Set.pair_comm,ring_axis (front site.fac)]

include site in
theorem inside : pole ∈ band D src dst ∧ mark ∈ band D src dst := by
  rw [site.bandEq]
  exact ⟨⟨.inl rfl,.inr (front site.fac).flip⟩,
    ⟨.inr (front (edge_symm site.fac)),.inr (front (turn site.fac))⟩⟩

include site in
theorem bud : Bud D (band D src dst) tip := by
  obtain ⟨fac,ne,out⟩ := outside_mem site.side
  refine ⟨.inr ⟨_,site.inside.1,_,site.inside.2,fac.1,(front (edge_symm fac)).flip,(front (turn fac)).flip⟩,?_⟩
  rw [site.bandEq]
  exact fun mem => out (mem.2.resolve_left ne.symm)

include site hl in
theorem changeMark (mem : alt ∈ band D src dst) (ne : alt ≠ pole) (touch : Edge D tip alt) :
    Site D src dst pole back alt tip := by
  obtain ⟨fac,nt,out⟩ := outside_mem site.side
  rw [site.bandEq] at mem
  have pa := mem.1.resolve_left ne.symm
  have ba := mem.2.resolve_left (show back ≠ alt by rintro rfl; exact out touch.flip)
  have ft := flag (from_long hl) hl.shell pa touch.flip (front (edge_symm fac))
  exact ⟨site.axis,flag (from_long hl) hl.shell (front site.fac) ba pa,
    mem_sdiff.mpr ⟨mem_link.mpr ft,fun bad => out (mem_third.mp ((mem_insert.mp bad).resolve_left nt)).2.1⟩⟩

include site hl in
theorem extra (mem : alt ∈ band D src dst) (ne : alt ≠ pole) (touch : Edge D tip alt)
    (diff : alt ≠ mark) : Wall D pole back mark tip := by
  have fresh := site.changeMark hl mem ne touch
  have adj := (competitor hl site.fac fresh.fac site.side fresh.side diff.symm).1
  exact ⟨alt,mem_third.mpr ⟨front (edge_symm fresh.fac),adj,front (turn fresh.fac)⟩,touch.flip⟩

include site hl in
theorem fork : Fork D (band D src dst) tip ↔ Wall D pole back mark tip := by
  constructor
  · rintro ⟨one,ho,two,ht,three,hh,ot,oh,th,eo,et,eh⟩
    by_contra hn
    have near {point} (mem : point ∈ band D src dst) (edge : Edge D tip point) :
        point = pole ∨ point = mark := or_iff_not_imp_left.mpr fun ne => by
      by_contra diff; exact hn (site.extra hl mem ne edge diff)
    rcases near ho eo with rfl|rfl <;> rcases near ht et with rfl|rfl <;>
      rcases near hh eh with rfl|rfl <;> contradiction
  rintro ⟨wing,hw,wt⟩
  obtain ⟨pw,mw,bw⟩ := mem_third.mp hw
  have fac := (outside_mem site.side).1
  have mem : wing ∈ band D src dst := by rw [site.bandEq]; exact ⟨.inr pw,.inr bw⟩
  exact ⟨_,site.inside.1,_,site.inside.2,_,mem,fac.1,pw.1,mw.1,
    (front (edge_symm fac)).flip,(front (turn fac)).flip,wt.flip⟩

include site hl in
theorem orient {peer opp second : V} (that : Site D src dst peer opp second other) (adj : Edge D tip other) :
    pole = peer ∧ back = opp := by
  have no : pole = opp → back = peer → False := by
    rintro rfl rfl
    obtain ⟨fa,na,ha⟩ := outside_mem site.side
    obtain ⟨fb,nb,hb⟩ := outside_mem that.side
    exact (square (from_long hl) hl.shell (front (edge_symm fa)) adj (front (edge_symm fb)).flip
      (front site.fac).flip nb.symm na).elim hb (fun he => ha he.flip)
  rcases site.axis with ⟨hs,hd⟩|⟨hs,hd⟩ <;> rcases that.axis with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    first | exact ⟨hs.symm.trans ha,hd.symm.trans hb⟩ | exact ⟨hd.symm.trans hb,hs.symm.trans ha⟩ |
      exact (no (hs.symm.trans ha) (hd.symm.trans hb)).elim | exact (no (hd.symm.trans hb) (hs.symm.trans ha)).elim

include site hl in
theorem neighbor (that : Site D src dst pole back alt other) (adj : Edge D tip other)
    (priv : ¬ Fork D (band D src dst) tip) : Site D src dst pole back mark other := by
  have strip : Strip D (band D src dst) := by rw [site.bandEq]; exact hub_strip hl (front site.fac)
  obtain ⟨common,mem,ne,first,second⟩ := strip.overlap site.bud that.bud adj site.inside.1
    (front (edge_symm (outside_mem site.side).1)).flip (front (edge_symm (outside_mem that.side).1)).flip
  have eq : common = mark := by by_contra diff; exact priv ((site.fork hl).mpr (site.extra hl mem ne first diff))
  exact eq ▸ that.changeMark hl mem ne second

include site hl qual in
theorem notBoth (that : Site D src dst pole back alt other) (adj : Edge D tip other)
    (forked : Fork D (band D src dst) tip) : ¬Fork D (band D src dst) other := by
  have strip : Strip D (band D src dst) := by rw [site.bandEq]; exact hub_strip hl (front site.fac)
  obtain ⟨common,mem,ne,first,second⟩ := strip.overlap site.bud that.bud adj site.inside.1
    (front (edge_symm (outside_mem site.side).1)).flip (front (edge_symm (outside_mem that.side).1)).flip
  have one := site.changeMark hl mem ne first
  have two := that.changeMark hl mem ne second
  exact fun forked' => (walls_far hl qual (edge_symm one.fac) one.side two.side
    ((one.fork hl).mp forked) ((two.fork hl).mp forked') adj.1).1 adj

end Site

theorem wall_rival (side : tip ∈ outside D pole back mark) (wall : Wall D pole back mark tip) :
    tip ∈ rivals D pole back mark := by
  obtain ⟨wing,hw,wt⟩ := wall
  obtain ⟨pw,mw,bw⟩ := mem_third.mp hw
  obtain ⟨ft,ne,_⟩ := outside_mem side
  exact mem_biUnion.mpr ⟨wing,mem_third.mpr ⟨pw,bw,mw⟩,
    mem_erase.mpr ⟨ne,mem_third.mpr ⟨front (edge_symm ft),front (turn ft),wt⟩⟩⟩

theorem outside_clear (ft : face D pole mark tip) (clear : ¬Close D back tip) :
    tip ∈ outside D pole back mark := mem_sdiff.mpr ⟨mem_link.mpr ft,fun bad => clear
      ((mem_insert.mp bad).imp Eq.symm (fun he => (mem_third.mp he).2.1))⟩

namespace Start
variable [DecidableEq V] (initial : Start D src dst marks pick) (solid : Solid D src dst marks pick)

theorem siteAt (port : initial.firstMenu.plan.Port) : ∃ back,
    Site D src dst (initial.firstMenu.first port) back (initial.firstMenu.last port)
      (initial.firstMenu.plan.lands port) := by
  let idx := (number (activeSpokes D src dst marks)).symm port.1
  refine ⟨root dst src idx.val.2,?_,arm_face initial.faces idx.val,((initial.arms _ idx.property).2 port.2).1⟩
  change (src = root src dst idx.val.2 ∧ dst = root dst src idx.val.2) ∨
    (src = root dst src idx.val.2 ∧ dst = root src dst idx.val.2)
  unfold root; split <;> simp

include hl solid in
theorem slotFork (port : initial.firstMenu.plan.Port) :
    Fork D (band D src dst) (initial.firstMenu.plan.lands port) ↔ ¬port.2 < 2 := by
  let idx := (number (activeSpokes D src dst marks)).symm port.1
  have axis : (src = root src dst idx.val.2 ∧ dst = root dst src idx.val.2) ∨
      (src = root dst src idx.val.2 ∧ dst = root src dst idx.val.2) := by unfold root; split <;> simp
  have here := initial.arms _ idx.property
  have site : Site D src dst (root src dst idx.val.2) (root dst src idx.val.2) (marks idx.val.1)
      (pick idx.val port.2) := ⟨axis,arm_face initial.faces idx.val,(here.2 port.2).1⟩
  refine (site.fork hl).trans ⟨?_,solid _ idx.property _⟩
  intro wall
  have ends := (here.2 port.2).2 (wall_rival site.side wall)
  omega

include hl qual solid in
theorem allWalls (port : initial.firstMenu.plan.Port) {point : V}
    (openAt : point ∈ openPorts D {src,dst} (initial.firstMenu.first port) (initial.firstMenu.last port))
    (forked : Fork D (band D src dst) point) :
    ∃ pos, initial.firstMenu.plan.hits point (port.1,pos) := by
  let idx := (number (activeSpokes D src dst marks)).symm port.1
  let rail := rivals D (root src dst idx.val.2) (root dst src idx.val.2) (marks idx.val.1)
  have fac := arm_face initial.faces idx.val
  have arms := initial.arms _ idx.property
  have known (pos) (large : ¬pos < 2) := wall_rival (arms.2 pos).1 (solid _ idx.property pos large)
  have ne := arms.1.ne (show (2 : Fin 4) ≠ 3 by decide)
  have eq : ({pick idx.val 2,pick idx.val 3} : Finset V) = rail := eq_of_subset_of_card_le
    (by simp [insert_subset_iff]; exact ⟨known 2 (by decide),known 3 (by decide)⟩)
    (by rw [card_pair ne]; exact rivals_card hl qual fac)
  obtain ⟨ft,out⟩ := open_iff.mp openAt
  have axis : (src = root src dst idx.val.2 ∧ dst = root dst src idx.val.2) ∨
      (src = root dst src idx.val.2 ∧ dst = root src dst idx.val.2) := by unfold root; split <;> simp
  have mem : point ∈ rail := by
    have clear : ¬Close D (root dst src idx.val.2) point := by
      intro bad
      apply out
      have first : Close D (root src dst idx.val.2) point := .inr (front (edge_symm ft))
      rw [ring_axis (front (initial.faces 0))]
      unfold root at first bad; split_ifs at first bad <;> constructor <;> assumption
    have site : Site D src dst (root src dst idx.val.2) (root dst src idx.val.2) (marks idx.val.1) point :=
      ⟨axis,fac,outside_clear ft clear⟩
    exact wall_rival site.side ((site.fork hl).mp forked)
  rw [← eq,mem_insert,mem_singleton] at mem
  rcases mem with he|he
  · exact ⟨2,he.symm,initial.full _⟩
  exact ⟨3,he.symm,initial.full _⟩

end Start
end
end CFMP7.Flow.Wave
