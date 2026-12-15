import Lean_Code.Foundations.Flow.SingleStepCorner

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics
variable {V : Type} {D : Ball.Complex V} {core : Set V}
  {pole src dst mid left right bridge : V}

theorem not_touch {tip base : V} (out : tip ∉ ringUp D core) (hp : pole ∈ core)
    (tp : Edge D tip pole) (hb : base ∈ core) (ne : base ≠ pole) : ¬Close D tip base := by
  rintro (he|he)
  · subst base; exact out (.inl hb)
  exact out (.inr ⟨_,hp,_,hb,ne.symm,tp,he⟩)

variable (hl : LongConstruction D) (strip : Strip D core)
  (old : pole ∈ core) (hs : Bud D core src) (hd : Bud D core dst)
  (out : mid ∉ ringUp D core) (mp : Edge D mid pole) (ms : Edge D mid src)
  (md : Edge D mid dst) (far : ¬ Close D src dst)

include hl old out mp ms md far in
theorem separated_old (ha : left ∈ core) (ne : left ≠ pole) (sa : Edge D src left)
    (hb : right ∈ core) (ne' : right ≠ pole) (db : Edge D dst right) : ¬Close D left right := by
  have ma := not_touch out old mp ha ne
  have mb := not_touch out old mp hb ne'
  have forbid {point} (away : ¬Close D mid point) (sp : Edge D src point) (dp : Edge D dst point) : False :=
    (square (from_long hl) hl.shell ms sp dp.flip md.flip (fun he => away (.inl he))
      (fun he => far (.inl he))).elim (fun he => away (.inr he)) (fun he => far (.inr he))
  rintro (eq|adj)
  · subst right; exact forbid ma sa db
  have sb : src ≠ right := by rintro rfl; exact far (.inr db.flip)
  have ad : left ≠ dst := by rintro rfl; exact far (.inr sa)
  rcases pentagon (from_long hl) hl.shell ms sa adj db.flip md.flip
    (fun he => ma (.inl he)) sb ad (fun he => mb (.inl he.symm)) (fun he => far (.inl he.symm)) with
      he|he|he|he|he
  · exact ma (.inr he)
  · exact forbid mb he db
  · exact forbid ma sa he.flip
  · exact mb (.inr he.flip)
  exact far (.inr he.flip)

def CanBridge (D : Ball.Complex V) (core : Set V) :=
  ∀ ⦃pole left right⦄, pole ∈ core → left ∈ core → right ∈ core → Edge D pole left →
    Edge D pole right → ¬Close D left right →
    ∃ bridge ∈ core, Edge D pole bridge ∧ Edge D bridge left ∧ Edge D bridge right

include hl strip old hs hd out mp ms md in
theorem meets (br : CanBridge D core) (ps : Edge D pole src) (pd : Edge D pole dst) :
    Close D src dst := by
  by_contra far
  obtain ⟨left,ha,na,sa⟩ := hs.other pole
  obtain ⟨right,hb,nb,db⟩ := hd.other pole
  have apart {first second : V} := separated_old (left := first) (right := second) hl old out mp ms md far
  have ab := apart ha na sa hb nb db
  have pa := (projected hl strip.joined strip.tight hs.2 old ha ps.flip sa).resolve_left na.symm
  have pb := (projected hl strip.joined strip.tight hd.2 old hb pd.flip db).resolve_left nb.symm
  have corner {center : V} (hc : center ∈ core) (pc : Edge D pole center)
      (ca : Edge D center left) (cb : Edge D center right) :
      ¬Close D center src ∧ ¬Close D center dst ∧
      (∃ point, Edge D pole point ∧ Edge D left point ∧ Edge D center point ∧ Edge D point src) ∧
      (∃ point, Edge D pole point ∧ Edge D center point ∧ Edge D right point ∧ Edge D point left) := by
    have cs : ¬Close D center src := by
      rintro (he|he)
      · subst center; exact hs.2 hc
      exact apart hc pc.1.symm he.flip hb nb db (.inr cb)
    have cd : ¬Close D center dst := by
      rintro (he|he)
      · subst center; exact hd.2 hc
      exact apart ha na sa hc pc.1.symm he.flip (.inr ca.flip)
    have cm : center ≠ mid := by rintro rfl; exact out (.inl hc)
    have ad : left ≠ dst := by rintro rfl; exact hd.2 ha
    have sb : src ≠ right := by rintro rfl; exact hs.2 hb
    have fca := flag (from_long hl) hl.shell pc ca pa
    have fas := flag (from_long hl) hl.shell pa sa.flip ps
    have fsm := flag (from_long hl) hl.shell ps ms.flip mp.flip
    have fmd := flag (from_long hl) hl.shell mp.flip md pd
    have fdb := flag (from_long hl) hl.shell pd db pb
    have fbc := flag (from_long hl) hl.shell pb cb.flip pc
    have ma := not_touch out old mp ha na
    have mb := not_touch out old mp hb nb
    exact ⟨cs,cd,hex_bend hl fca fas fsm fmd fdb fbc cs (far_rev ma) far mb (far_rev cd)
      (far_rev ab) cm ad sb,hex_bend hl fbc fca fas fsm fmd fdb (far_rev ab) cs (far_rev ma)
        far mb (far_rev cd) sb.symm cm ad⟩
  obtain ⟨bridge,hc,pc,ca,cb⟩ := br old ha hb pa pb ab
  obtain ⟨cs,_,one,point,pp,cp,bp,ap⟩ := corner hc pc ca cb
  have mem : point ∈ core := by
    by_contra hn
    exact ab (projected hl strip.joined strip.tight hn ha hb ap bp.flip)
  obtain ⟨ts,_,two,_⟩ := corner mem pp ap bp.flip
  exact no_two_bends hl (flag (from_long hl) hl.shell pa ca.flip pc)
    (flag (from_long hl) hl.shell pa sa.flip ps) (flag (from_long hl) hl.shell pa ap.flip pp)
    cp cs ts one two

theorem hub_bridge (axis : Edge D left right) : CanBridge D (hub D left right) := by
  intro pole src dst hp hs hd _ _ hn
  have ends {point} (ps : Close D point src) (pd : Close D point dst) :
      Edge D point src ∧ Edge D point dst := by
    rcases ps with he|he
    · subst src; contradiction
    rcases pd with eq|eq
    · subst dst; exact (hn (.inr he.flip)).elim
    exact ⟨he,eq⟩
  rcases hp.1 with he|he
  · subst pole
    exact ⟨right,⟨.inr axis,.inl rfl⟩,axis,ends hs.2 hd.2⟩
  exact ⟨left,⟨.inl rfl,.inr axis.flip⟩,he.flip,ends hs.1 hd.1⟩

variable [Fintype V]

theorem same_pole (sa : Span D core pole src) (sb : Span D core bridge dst)
    (ha : mid ∈ openPorts D core pole src) (hb : mid ∈ openPorts D core bridge dst) :
    pole = bridge := by
  obtain ⟨fa,out⟩ := open_iff.mp ha
  exact (sa.child fa out).1.fresh.unique sa.old sb.old (front (edge_symm fa)).flip
    (front (edge_symm (open_iff.mp hb).1)).flip

include hl strip in
theorem same_layer (br : CanBridge D core) (sa : Span D core pole src) (sb : Span D core pole dst)
    (ha : mid ∈ openPorts D core pole src) (hb : mid ∈ openPorts D core pole dst) :
    Close D src dst := by
  obtain ⟨fa,out⟩ := open_iff.mp ha
  obtain ⟨fb,_⟩ := open_iff.mp hb
  exact meets hl strip sa.old sa.fresh sb.fresh out (front (edge_symm fa)).flip
    (front (turn fa)).flip (front (turn fb)).flip br sa.adj sb.adj

include hl strip in
theorem two_sources (br : CanBridge D core) (sa : Span D core pole src) (sb : Span D core pole dst)
    (sc : Span D core pole left) (ha : mid ∈ openPorts D core pole src)
    (hb : mid ∈ openPorts D core pole dst) (hc : mid ∈ openPorts D core pole left)
    (ne : src ≠ dst) : left = src ∨ left = dst := by
  by_contra! hn
  exact no_link_triangle hl (edge_symm (open_iff.mp ha).1) (edge_symm (open_iff.mp hb).1)
    (edge_symm (open_iff.mp hc).1) ((same_layer hl strip br sa sb ha hb).resolve_left ne)
    ((same_layer hl strip br sa sc ha hc).resolve_left hn.1.symm)
    ((same_layer hl strip br sb sc hb hc).resolve_left hn.2.symm)

end CFMP7.Flow.Wave
