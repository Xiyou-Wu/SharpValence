import Lean_Code.Foundations.Geometry.DevelopFaith

namespace CFMP7.Combinatorics
open Flags Component Filter
open Realization (Idx)

variable {Base Cell : Type} {input : Realization.Pairing Base} {oriented : Pairing Base}
  {pairing : Pairing Cell} {marking : Marking pairing oriented}
  {rel : Relabel input (Glue.pairing oriented)}

theorem Window.mate_eq_of_seen (win : Window marking rel) {src dst : Cell} {skip : Idx}
    (hsrc : src ∈ win.seen) (hdst : dst ∈ win.seen)
    (hmate : (pairing.mate (src,skip)).1 ∈ win.seen) (hne : src ≠ dst)
    (common : ∀ corner, corner ≠ skip → win.v src corner ∈ Set.range (win.v dst)) :
    (pairing.mate (src,skip)).1 = dst := by
  have pick : ∀ omitIdx : Idx, ∃ one two three : Idx,
      one ≠ omitIdx ∧ two ≠ omitIdx ∧ three ≠ omitIdx ∧
      one ≠ two ∧ one ≠ three ∧ two ≠ three := by decide
  obtain ⟨one,two,three,hfirst,hsecond,hthird,h12,h13,h23⟩ := pick skip
  have orders (cell : Cell) (seen : cell ∈ win.seen)
      (shared : ∀ corner, corner ≠ skip → win.v src corner ∈ Set.range (win.v cell)) :
      Ball.oriented (win.block cell) (win.v src one) (win.v src two) (win.v src three) ∨
      Ball.oriented (win.block cell) (win.v src two) (win.v src one) (win.v src three) := by
    apply Winding.face_order ((win.simple hsrc).ne h12) ((win.simple hsrc).ne h13)
      ((win.simple hsrc).ne h23)
    · rw [Ball.contains,← win.rangeEq seen]
      exact ⟨shared one hfirst,shared two hsecond⟩
    · rw [← win.rangeEq seen]
      exact shared three hthird
  have source := orders src hsrc (fun corner _ => ⟨corner,rfl⟩)
  have target := orders dst hdst common
  have other := orders _ hmate (fun corner hcorner =>
    ⟨_,(win.across (src,skip) hsrc hmate corner hcorner).symm⟩)
  have coherent := win.l.ok.2.2.1
  have excludeMate := coherent _ (win.mem _ hsrc) _ (win.mem _ hmate)
    (win.different (f := (src,skip)) hsrc hmate).symm
  have excludeDst := coherent _ (win.mem _ hsrc) _ (win.mem _ hdst)
    (fun eq => hne (win.unique hsrc hdst eq))
  by_contra wrong
  have excludeBoth := coherent _ (win.mem _ hmate) _ (win.mem _ hdst)
    (fun eq => wrong (win.unique hmate hdst eq))
  rcases source with pos | neg
  · exact excludeBoth _ _ _ (other.resolve_left (excludeMate _ _ _ pos))
      (target.resolve_left (excludeDst _ _ _ pos))
  · exact excludeBoth _ _ _ (other.resolve_right (excludeMate _ _ _ neg))
      (target.resolve_right (excludeDst _ _ _ neg))

namespace Growing
variable (tower : Growing rel) {stage : ℕ} {base : Base} {src dst : Sheet oriented}

private theorem seen_later (hsrc : src ∈ (tower.w stage base).seen) :
    ∀ᶠ later in atTop, src ∈ (tower.w later base).seen := by
  have mono : Monotone (fun level => (tower.w level base).seen) :=
    monotone_nat_of_le_succ (fun level => tower.keep level base)
  exact (eventually_ge_atTop stage).mono fun _ bound => mono bound hsrc

private theorem linked_endpoint {first last : Flag (Sheet oriented)}
    (seen : first.1.1 ∈ (tower.w stage base).seen)
    (path : Linked (restricted oriented) first last) (side : Bool) :
    ∀ᶠ later in atTop, last.1.1 ∈ (tower.w later base).seen ∧
      ∃ tip : Bool, (tower.w later base).v last.1.1 (Slot.endVertex last tip) =
        (tower.w later base).v first.1.1 (Slot.endVertex first side) := by
  induction path with
  | start => exact (tower.seen_later seen).mono fun _ here => ⟨here,side,rfl⟩
  | @flip flag _ ih =>
    filter_upwards [ih] with later step
    obtain ⟨here,tip,eq⟩ := step
    exact ⟨here,!tip,(congrArg ((tower.w later base).v flag.1.1) (Slot.B_end flag tip)).trans eq⟩
  | @cross flag _ ih =>
    obtain ⟨level,here,_⟩ := ih.exists
    filter_upwards [ih,tower.seen_later (tower.add level base _ here flag.1.2)] with later step nextSeen
    obtain ⟨current,tip,eq⟩ := step
    exact ⟨nextSeen,!tip,((tower.w later base).end_G (z := flag) current nextSeen tip).trans eq⟩

private theorem shared_later {skip : Idx}
    (hsrc : src ∈ (tower.w stage base).seen) (hdst : dst ∈ (tower.w stage base).seen)
    (common : ∀ corner, corner ≠ skip →
      (tower.w stage base).v src corner ∈ Set.range ((tower.w stage base).v dst)) :
    ∀ᶠ later in atTop, ∀ corner, corner ≠ skip →
      (tower.w later base).v src corner ∈ Set.range ((tower.w later base).v dst) := by
  refine eventually_all.mpr fun corner => ?_
  by_cases omitted : corner = skip
  · exact Eventually.of_forall fun _ ne => (ne omitted).elim
  have pick : ∀ faceIdx cornerIdx : Idx, cornerIdx ≠ faceIdx →
      ∃ pos : Fin 3, cornerIdx = vertex (faceIdx,pos) := by decide
  have miss : ∀ faceIdx pos, vertex (faceIdx,pos) ≠ faceIdx := by decide
  obtain ⟨pos,rfl⟩ := pick skip corner omitted
  let flag : Flag (Sheet oriented) := ((src,skip),pos)
  let win := tower.w stage base
  have inside : Ball.contains (win.block dst) (win.a flag) (win.b flag) := by
    rw [Ball.contains,← win.rangeEq hdst]
    exact ⟨common _ (miss skip pos),common _ (miss skip (Flags.next pos))⟩
  obtain ⟨last,equalEdge,ends⟩ := win.incident (z := flag) hsrc hdst inside
  have path := (edge_connected (restricted oriented)).reach flag last equalEdge
  filter_upwards [tower.linked_endpoint hsrc path false] with later step _
  obtain ⟨tip,eq⟩ := step.2
  rw [← ends]
  exact ⟨Slot.endVertex last tip,eq⟩

theorem fullFaces (stage : ℕ) (base : Base) : (tower.w stage base).FullFaces := by
  intro src hsrc dst hdst skip hne common
  obtain ⟨later,hs,hd,hm,hface⟩ := ((tower.seen_later hsrc).and ((tower.seen_later hdst).and
    ((tower.seen_later (tower.add stage base _ hsrc skip)).and
      (tower.shared_later hsrc hdst common)))).exists
  exact (tower.w later base).mate_eq_of_seen hs hd hm hne hface

theorem faithful (shell : Shellable (tower.w stage base).l.ball)
    (hsrc : src ∈ (tower.w stage base).seen) (hdst : dst ∈ (tower.w stage base).seen)
    {left right : Idx} (eq : (tower.w stage base).v src left = (tower.w stage base).v dst right) :
    vertexOf (restricted oriented) src left = vertexOf (restricted oriented) dst right :=
  Window.faithful (tower.fullFaces stage base) shell hsrc hdst eq

end Growing
end CFMP7.Combinatorics
