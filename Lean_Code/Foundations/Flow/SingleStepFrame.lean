import Lean_Code.Foundations.Flow.SingleStepPaths

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {core : Set V}
  {src dst : V} {batch : Batch V}

structure Frame (D : Ball.Complex V) (core : Set V) (src dst : V) (batch : Batch V) where
  size : ℕ
  pairs : Fin size → V × V
  read : ∀ path : batch.Path, Fin ((batch.mid path).length+1) → Option (Fin size)
  spans : ∀ idx, Span D core (pairs idx).1 (pairs idx).2
  active : ∀ idx, inner D (pairs idx).1 (pairs idx).2
  unique : Function.Injective pairs
  lines : ∀ path, Line D pairs src dst (batch.mid path) (List.ofFn (read path))
  inside : ∀ point ∈ support batch.mid batch.w, point ∈ ringUp D core

namespace Frame
variable (frame : Frame D core src dst batch)

structure Menu (frame : Frame D core src dst batch) where
  rows : Fin frame.size → Row
  pick : Fin frame.size → Fin 4 → V
  openAt : ∀ idx slot, pick idx slot ∈ openPorts D core (frame.pairs idx).1 (frame.pairs idx).2

namespace Menu
variable {frame} (menu : frame.Menu)

def plan : Schedule batch := ⟨frame.size,frame.read,menu.rows,menu.pick⟩

theorem reads : menu.plan.Reads D (fun _ => (src,dst)) := by
  intro path _
  exact Line.along (plan := menu.plan) frame.active (fun idx slot => (open_iff.mp (menu.openAt idx slot)).1)
    (frame.lines path)

theorem fresh : menu.plan.Fresh := by
  intro idx slot mem
  exact (open_iff.mp (menu.openAt idx slot)).2 (frame.inside _ mem)

theorem inside (hw : ∀ path, 0 ≤ batch.w path) :
    ∀ point ∈ support menu.plan.next.mid menu.plan.next.w, point ∈ ringUp D (ringUp D core) := by
  intro point mem
  by_contra hn
  have avoid (idx : Fin menu.plan.n) (slot : Fin 4) : menu.plan.dst idx slot ≠ point := by
    intro he
    obtain ⟨hf,out⟩ := open_iff.mp (menu.openAt idx slot)
    exact hn (he ▸ ((frame.spans idx).child hf out).1.fresh.1)
  have pos : 0 < load menu.plan.next point := (through_pos _ _ (menu.plan.nonneg hw) _).mpr mem
  rw [menu.plan.received] at pos
  simp only [if_neg (avoid _ _),sum_const_zero,mul_zero,add_zero] at pos
  exact hn (.inl (frame.inside point ((through_pos _ _ hw point).mp pos)))

def side (idx : Fin frame.size) (slot : Fin 4) (rev : Bool) :=
  (endpoint (frame.pairs idx) rev,menu.pick idx slot)

theorem onSide (idx : Fin frame.size) (slot : Fin 4) (rev : Bool) :
    Span D (ringUp D core) (menu.side idx slot rev).1 (menu.side idx slot rev).2 := by
  obtain ⟨hf,out⟩ := open_iff.mp (menu.openAt idx slot)
  have both := (frame.spans idx).child hf out
  cases rev
  · exact both.1
  exact both.2

def live : Finset (V × V) := univ.filter (fun pair => inner D pair.1 pair.2 ∧
    ∃ idx slot rev, pair = menu.side idx slot rev)

abbrev count := Fintype.card ↥menu.live

def index := Fintype.equivFin ↥menu.live

def point (key : Fin menu.count) := (menu.index.symm key).val

def tag (idx : Fin frame.size) (slot : Fin 4) (rev : Bool) :=
  if mem : menu.side idx slot rev ∈ menu.live then some (menu.index ⟨_,mem⟩) else none

theorem tag_iff (idx slot rev key) : menu.tag idx slot rev = some key ↔ menu.side idx slot rev = menu.point key := by
  by_cases mem : menu.side idx slot rev ∈ menu.live
  · rw [tag,dif_pos mem,Option.some.injEq,← menu.index.symm.injective.eq_iff,
      Equiv.symm_apply_apply,← Subtype.val_inj]
    rfl
  rw [tag,dif_neg mem]
  simp [show menu.side idx slot rev ≠ menu.point key from
    fun he => mem (he.symm ▸ (menu.index.symm key).property)]

theorem leg (idx slot rev) : Agrees D menu.point (endpoint (frame.pairs idx) rev)
    (menu.pick idx slot) (menu.tag idx slot rev) := by
  cases eq : menu.tag idx slot rev with
  | none =>
    change rim D (menu.side idx slot rev).1 (menu.side idx slot rev).2
    by_contra hn
    have adj := (menu.onSide idx slot rev).adj
    have mem : menu.side idx slot rev ∈ menu.live :=
      mem_filter.mpr ⟨mem_univ _,⟨adj.1,adj.2,hn⟩,idx,slot,rev,rfl⟩
    rw [tag,dif_pos mem] at eq
    contradiction
  | some key =>
    have he := (menu.tag_iff _ _ _ _).mp eq
    exact ⟨false,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem nextLines : ∃ moves : menu.plan.Successors menu.count, moves.toEdge = menu.tag ∧
    ∀ path, Line D menu.point src dst (menu.plan.next.mid path) (List.ofFn (moves.read path)) := by
  choose rev ok using fun path => (frame.lines path).expand menu.leg menu.rows
  refine ⟨⟨rev,menu.tag⟩,rfl,?_⟩
  intro path
  rw [Schedule.Successors.read_order]
  let moves : menu.plan.Successors menu.count := ⟨rev,menu.tag⟩
  have gaps (pos) : menu.plan.plan path.1 pos = placed menu.rows menu.pick (frame.read path.1 pos) := by
    simp only [Schedule.plan,sharedPlan,plan,placed]
    cases frame.read path.1 pos <;> rfl
  have words (pos) : moves.word path.1 pos (path.2 pos) =
      marksFor menu.tag (frame.read path.1 pos) (rev path.1 pos) (path.2 pos) := by
    simp only [moves,Schedule.Successors.word,plan,marksFor]
    cases frame.read path.1 pos <;> rfl
  change Line D menu.point src dst (insertAtGaps (batch.mid path.1) fun pos =>
    (menu.plan.plan path.1 pos).insert (path.2 pos)) (moves.words path)
  simp only [Schedule.Successors.words,gaps,words]
  exact ok path.1 path.2

def moves := menu.nextLines.choose

theorem separated : menu.moves.separated := by
  intro port key first second
  have he : menu.moves.toEdge = menu.tag := menu.nextLines.choose_spec.1
  rw [he,tag_iff] at first second
  exact (frame.active port.1).1 (congrArg Prod.fst (first.trans second.symm))

def advance (hw : ∀ path, 0 ≤ batch.w path) : Frame D (ringUp D core) src dst menu.plan.next where
  size := menu.count
  pairs := menu.point
  read := menu.moves.read
  spans := by
    intro key
    obtain ⟨idx,slot,rev,eq⟩ := (mem_filter.mp (menu.index.symm key).property).2.2
    unfold point
    rw [eq]
    exact menu.onSide idx slot rev
  active := fun key => (mem_filter.mp (menu.index.symm key).property).2.1
  unique := fun _ _ he => menu.index.symm.injective (Subtype.ext he)
  lines := menu.nextLines.choose_spec.2
  inside := menu.inside hw

def PairPrices := ∀ point first second, menu.plan.hits point first → menu.plan.hits point second →
  first ≠ second → Compatible (menu.plan.inlet first) (menu.plan.inlet second)

def Distinct := ∀ point first second, menu.plan.hits point first → menu.plan.hits point second →
  first.1 = second.1 → first = second

theorem binary (hl : LongConstruction D) (strip : Strip D core) (br : CanBridge D core)
    (prices : menu.PairPrices) (distinct : menu.Distinct) : menu.plan.Binary := by
  intro point first second ha hb ne
  refine ⟨prices point first second ha hb ne,?_⟩
  have landed (port : menu.plan.Port) (hit : menu.plan.hits point port) :
      point ∈ openPorts D core (frame.pairs port.1).1 (frame.pairs port.1).2 := by
    rw [← hit.1]
    exact menu.openAt _ _
  have firstOpen := landed first ha
  have unify (port : menu.plan.Port) (hit : menu.plan.hits point port) :
      (frame.pairs first.1).1 = (frame.pairs port.1).1 :=
    same_pole (frame.spans _) (frame.spans _) firstOpen (landed _ hit)
  have same (port : menu.plan.Port) (hit : menu.plan.hits point port) :
      Span D core (frame.pairs first.1).1 (frame.pairs port.1).2 ∧
      point ∈ openPorts D core (frame.pairs first.1).1 (frame.pairs port.1).2 := by
    rw [unify _ hit]
    exact ⟨frame.spans _,landed _ hit⟩
  have diff : (frame.pairs first.1).2 ≠ (frame.pairs second.1).2 := fun he =>
    ne (distinct point _ _ ha hb (frame.unique (Prod.ext (unify _ hb) he)))
  intro third hc
  rcases two_sources hl strip br (frame.spans first.1) (same _ hb).1 (same _ hc).1
    firstOpen (same _ hb).2 (same _ hc).2 diff with he|he
  · exact .inl (distinct point _ _ hc ha (frame.unique (Prod.ext (unify _ hc).symm he)))
  exact .inr (distinct point _ _ hc hb (frame.unique (Prod.ext ((unify _ hc).symm.trans (unify _ hb)) he)))

end Menu
end Frame
end
end CFMP7.Flow.Wave
