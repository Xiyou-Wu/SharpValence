import Lean_Code.Foundations.Combinatorics.StepChain
import Lean_Code.Foundations.Combinatorics.OrientedLink

noncomputable section
namespace CFMP7.Combinatorics.StepTower.SeedStar
open Ball Flags Component Finset Expansion AxisPath Winding.Relative
open scoped Classical

variable {V T : Type} {D E : Ball.Complex V} {root cell : Tet V} {a b x y z point : V}

def Front (D : Ball.Complex V) (x y : V) (count : ℕ) :=
  rim D x y ∧ valence D x y = count

theorem rim_flip (hr : rim D x y) : rim D y x := by
  obtain ⟨_,ho⟩ := hr
  exact outer_edge ho ho.1.1.symm (by tauto) (by tauto)

theorem Front.flip {count : ℕ} (hf : Front D x y count) : Front D y x count :=
  ⟨rim_flip hf.1,Collar.reverse.trans hf.2⟩

theorem Front.path {count : ℕ} (hf : Front D x y (count+1)) (shell : Shellable D) :
    ∃ left right, Nonempty (AxisPath D x y left right count) := by
  obtain ⟨left,right,size,⟨fan⟩⟩ := shell.path _ _ hf.1
  have eq : valence D x y = size+1 := fan.c.degree fan.chain fan.allSeg
  have : size = count := Nat.add_right_cancel (eq.symm.trans hf.2)
  subst size
  exact ⟨left,right,⟨fan⟩⟩

theorem front_of_count (long : LongConstruction D) (ne : x ≠ y) {count : ℕ}
    (pos : 0 < count) (small : count < 7) (eq : valence D x y = count) : Front D x y count := by
  refine ⟨?_,eq⟩
  by_contra hn
  obtain ⟨cell,hm⟩ := card_pos.mp (show 0 < valence D x y by omega)
  have bound := long.high x y ⟨ne,⟨cell,mem_filter.mp hm⟩,hn⟩
  omega

theorem short_of_bound (long : LongConstruction D)
    (bound : ∀ x y, rim D x y → valence D x y ≤ 3) : Short D := by
  intro left right hr
  obtain ⟨_,_,size,⟨fan⟩⟩ := long.shell.path _ _ hr
  have eq : valence D left right = size+1 := fan.c.degree fan.chain fan.allSeg
  have := bound _ _ hr
  exact ⟨_,_,_,by omega,⟨fan⟩⟩

def panels (D : Ball.Complex V) (a b z : V) :=
  D.blocks.filter fun cell => contains cell a b ∧ z ∈ Set.range cell

theorem mem_panels : cell ∈ panels D a b z ↔
    cell ∈ D.blocks ∧ contains cell a b ∧ z ∈ Set.range cell := mem_filter

open Winding.Radii.Count in
theorem same_block (hr : root ∈ D.blocks) (hc : cell ∈ D.blocks)
    (sub : Set.range root ⊆ Set.range cell) : cell = root := by
  have eq : verts root = verts cell := eq_of_subset_of_card_le
    (fun _ hm => vmem.mpr (sub (vmem.mp hm)))
    (by rw [vcard (D.simple _ hr),vcard (D.simple _ hc)])
  apply D.once _ hc _ hr
  ext vertex
  rw [← vmem,← vmem,eq]

theorem unique_valence (hr : root ∈ D.blocks) (hc : contains root a b)
    (only : ∀ cell ∈ D.blocks, contains cell a b → cell = root) : valence D a b = 1 := by
  apply card_eq_one.mpr
  refine ⟨root,?_⟩
  ext cell
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => only _ h.1 h.2,by rintro rfl; exact ⟨hr,hc⟩⟩

theorem away (hi : Ball.inner D a b) (hr : rim D x y) :
    (x ≠ a ∧ x ≠ b) ∨ (y ≠ a ∧ y ≠ b) := by
  have ne := hr.choose_spec.1.1
  by_contra! hn
  have hx : x = a ∨ x = b := by grind
  have hy : y = a ∨ y = b := by grind
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne rfl
  · exact hi.2.2 hr
  · exact hi.2.2 (rim_flip hr)
  exact ne rfl

structure Single (D : Ball.Complex V) (a b : V) : Prop where
  axis : Ball.inner D a b
  cover : ∀ cell ∈ D.blocks, contains cell a b

theorem Single.card (star : Single D a b) : D.blocks.card = valence D a b := by
  rw [valence,filter_true_of_mem star.cover]

theorem Single.opposite (star : Single D a b) (hr : root ∈ D.blocks)
    (support : Set.range root = {a,b,x,y}) (hc : cell ∈ D.blocks)
    (pair : contains cell x y) : cell = root := by
  apply same_block hr hc
  rw [support]
  obtain ⟨ha,hb⟩ := star.cover _ hc
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨ha,hb,pair⟩

variable [Fintype V]

open StarBlock in
theorem two (ok : Qualified D) (hi : Ball.inner D a b) (hf : face D a b z) :
    (panels D a b z).card = 2 := by
  let corner : ↥(link D a b) := ⟨z,mem_link.mpr hf⟩
  have hp : ∃ left : StarBlock D a b, plus hi.1 left = corner := by
    by_contra! hn
    exact hi.2.2 ⟨_,outer_missing ok hi.1 corner (.inl hn)⟩
  have hm : ∃ right : StarBlock D a b, minus hi.1 right = corner := by
    by_contra! hn
    exact hi.2.2 ⟨_,outer_missing ok hi.1 corner (.inr hn)⟩
  obtain ⟨left,hl⟩ := hp
  obtain ⟨right,hr⟩ := hm
  have ne : left.val ≠ right.val := by
    intro he
    have : left = right := Subtype.ext he
    subst right
    exact (by decide : (2 : Fin 4) ≠ 3) ((perm hi.1 left).injective
      (D.simple _ left.mem (congrArg Subtype.val (hl.trans hr.symm))))
  have eq : panels D a b z = {left.val,right.val} := by
    ext cell
    rw [mem_panels,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hc,pair,hz⟩
      let src : StarBlock D a b := ⟨cell,mem_filter.mpr ⟨hc,pair⟩⟩
      rcases src.split hi.1 corner hz with he|he
      · exact .inl (congrArg Subtype.val (plus_inj ok hi.1 (he.trans hl.symm)))
      exact .inr (congrArg Subtype.val (minus_inj ok hi.1 (he.trans hr.symm)))
    rintro (rfl|rfl)
    · exact ⟨left.mem,left.inc,_,congrArg Subtype.val hl⟩
    exact ⟨right.mem,right.inc,_,congrArg Subtype.val hr⟩
  simp [eq,ne]

theorem spoke_count (ok : Qualified D) (hi : Ball.inner D a b) (hf : face D a b z)
    (only : ∀ cell ∈ D.blocks, z ∈ Set.range cell → contains cell a b)
    (hp : point = a ∨ point = b) : valence D point z = 2 := by
  rw [← two ok hi hf,valence,panels]
  congr 1
  ext cell
  simp only [mem_filter,contains] at only ⊢
  grind

theorem at_most_two (ok : Qualified D) (hi : Ball.inner D a b) (hr : rim D x y)
    (only : ∀ cell ∈ D.blocks, contains cell x y → contains cell a b) : valence D x y ≤ 2 := by
  have off := away hi hr
  obtain ⟨_,⟨_,_,_,root,hm,pair,_⟩,_⟩ := hr
  have main := only _ hm pair
  rcases off with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← two ok hi (show face D a b x from ⟨hi.1,ha.symm,hb.symm,root,hm,main,pair.1⟩)]
    apply card_le_card
    intro cell hc
    obtain ⟨hs,he⟩ := mem_filter.mp hc
    exact mem_panels.mpr ⟨hs,only _ hs he,he.1⟩
  rw [← two ok hi (show face D a b y from ⟨hi.1,ha.symm,hb.symm,root,hm,main,pair.2⟩)]
  apply card_le_card
  intro cell hc
  obtain ⟨hs,he⟩ := mem_filter.mp hc
  exact mem_panels.mpr ⟨hs,only _ hs he,he.2⟩

theorem Single.short (star : Single D a b) (ok : Qualified D) (long : LongConstruction D) :
    Short D := short_of_bound long fun _ _ hr =>
  (at_most_two ok star.axis hr (fun _ hc _ => star.cover _ hc)).trans (by decide)

theorem Single.spokes (star : Single D a b) (ok : Qualified D) (long : LongConstruction D)
    (hf : face D a b z) : Front D a z 2 ∧ Front D z b 2 := by
  have count := fun {point} (hp : point = a ∨ point = b) =>
    spoke_count ok star.axis hf (fun _ hc _ => star.cover _ hc) hp
  exact ⟨front_of_count long hf.2.1 (by decide) (by decide) (count (.inl rfl)),
    (front_of_count long hf.2.2.1 (by decide) (by decide) (count (.inr rfl))).flip⟩

variable [Fintype T] {Q : Pairing T} {P : Realization.Pairing T} {sheet : Sheet Q}
  {left right : Fin 4}

def size (sheet : Sheet Q) (left right : Fin 4) :=
  target Q (Glue.lookup (edge (restricted Q)) sheet left right)

structure Ready (sheet : Sheet Q) (root : Tet V) (D : Ball.Complex V) where
  oriented : OrientedConstruction D
  long : LongConstruction D
  mem : root ∈ D.blocks
  paint : Paint (restricted Q) D
  valid : Exact paint
  tag : (paint.dye root).tag = sheet
  num : ∀ idx, (paint.dye root).num (root idx) = idx

omit [Fintype V] in
theorem piece_axis {support : Set V} {extra : List V} (hs : support ∈ pieces a b x y extra) :
    a ∈ support ∧ b ∈ support := by
  induction extra generalizing y with
  | nil => simp [pieces] at hs; simp [hs]
  | cons vertex tail ih =>
    rw [pieces,Set.mem_insert_iff] at hs
    rcases hs with rfl|hs
    · simp
    exact ih hs

theorem Ready.fill (start : Ready sheet root D) (ne : left ≠ right)
    (only : ∀ cell ∈ D.blocks, contains cell (root left) (root right) → cell = root)
    (extra : List V) (fresh : ∀ vertex ∈ extra, ¬Used D vertex) (nd : extra.Nodup)
    (large : 5 ≤ extra.length) (count : extra.length + 2 = size sheet left right) :
    ∃ E : Ball.Complex V, Nonempty (Ready sheet root E) ∧ D.blocks ⊆ E.blocks ∧
      (∀ vertex, Used E vertex ↔ Used D vertex ∨ vertex ∈ extra) ∧
      Ball.inner E (root left) (root right) ∧
      ∀ cell ∈ E.blocks, cell ∈ D.blocks ∨ (contains cell (root left) (root right) ∧
        ∀ vertex ∈ Set.range cell, vertex ∈ Set.range root ∨ vertex ∈ extra) := by
  have pair : contains root (root left) (root right) := ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  obtain ⟨first,last,num,⟨fan⟩⟩ := AxisPath.one start.mem ((D.simple _ start.mem).ne ne) pair only
  have eq : valence D (root left) (root right) = num+1 := fan.c.degree fan.chain fan.allSeg
  rw [unique_valence start.mem pair only] at eq
  have zero : num = 0 := by omega
  have hfirst := fan.start.2
  have hlast := fan.last_triple.2
  rw [only _ (fan.mem _) fan.start.1] at hfirst
  rw [only _ (fan.mem _) fan.last_triple.1] at hlast
  obtain ⟨next,orient,long,sub,supp,used,hi,_,trace⟩ := fan.fill_trace start.oriented start.long
    extra fresh nd (by omega) (by intro he; rw [he,List.length_nil] at large; omega)
  obtain ⟨paint,same,valid⟩ := StepTower.extend trace start.paint start.valid (by
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    refine ⟨_,start.mem,pair,?_⟩
    rw [Dye.edge,start.tag,start.num,start.num,zero,zero_add]
    exact count)
  have hold := same _ start.mem
  refine ⟨next,⟨⟨orient,long,sub start.mem,paint,valid,by rw [← hold,start.tag],
    by rw [← hold]; exact start.num⟩⟩,sub,used,hi,?_⟩
  intro cell hc
  have hs : Set.range cell ∈ supports next := ⟨⟨cell,hc⟩,rfl⟩
  rw [supp] at hs
  rcases hs with ⟨⟨old,ho⟩,he⟩|hs
  · have heq := next.once old (sub ho) cell hc he
    exact .inl (heq ▸ ho)
  refine .inr ⟨piece_axis hs,?_⟩
  intro vertex hv
  rcases piece_member hs hv with rfl|rfl|rfl|rfl|hm
  · exact .inl ⟨_,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inl hfirst
  · exact .inl hlast
  exact .inr hm

theorem one_fan (sheet : Sheet Q) (simple : Function.Injective root) (ne : left ≠ right)
    (extra : List V) (fresh : ∀ vertex ∈ extra, vertex ∉ Set.range root) (nd : extra.Nodup)
    (large : 5 ≤ extra.length) (count : extra.length + 2 = size sheet left right) :
    ∃ D : Ball.Complex V, Nonempty (Ready sheet root D) ∧ Single D (root left) (root right) ∧
      ∀ vertex, Used D vertex ↔ vertex ∈ Set.range root ∨ vertex ∈ extra := by
  let first : Ball.Complex V := ⟨{root},by simpa using simple,by simp⟩
  have hb : first.blocks = {root} := rfl
  have used (vertex) : Used first vertex ↔ vertex ∈ Set.range root := by simp [Used,hb]
  let paint := Paint.single (restricted Q) hb sheet
  have valid : Exact paint := by
    intro src dst hi
    have := (LongConstruction.single hb).high _ _ hi
    have bound : valence first src dst ≤ 1 := (card_filter_le _ _).trans (by simp [hb])
    omega
  let start : Ready sheet root first := ⟨.single hb,.single hb,mem_singleton_self _,paint,valid,
    rfl,Function.leftInverse_invFun simple⟩
  obtain ⟨next,ready,_,vertices,axis,cover⟩ := start.fill ne (by simp [hb]) extra
    (fun vertex hv hu => fresh _ hv ((used vertex).mp hu)) nd large count
  refine ⟨next,ready,⟨axis,?_⟩,fun vertex => by rw [vertices,used]⟩
  intro cell hc
  rcases cover _ hc with hm|hm
  · rw [hb,mem_singleton] at hm
    subst cell
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  exact hm.1

namespace Ready
variable (start : Ready sheet root D) (used : ∀ vertex, Used D vertex) (sh : Short D)

def stage : Stage Q :=
  ⟨V,inferInstance,⟨root 0⟩,⟨fun vertex => (Fintype.equivFin V vertex).val,
    Fin.val_injective.comp (Fintype.equivFin V).injective⟩,D,start.oriented,start.long,used,sh,
    start.paint,start.valid⟩

def center : (start.stage used sh).Cell := ⟨root,start.mem⟩

theorem straight : (start.stage used sh).verts (start.center used sh) = root := by
  funext idx
  have eq := (start.stage used sh).verts_num (start.center used sh) (point := root idx) ⟨idx,rfl⟩
  exact (congrArg ((start.stage used sh).verts (start.center used sh)) (start.num idx).symm).trans eq

end Ready

attribute [local instance] Stage.finite Stage.live

theorem single (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (sheet : Sheet Q) (ne : left ≠ right) :
    ∃ src : Stage Q, ∃ base : src.Cell, src.tag base = sheet ∧ src.verts base = base.val ∧
      Single src.ball (base.val left) (base.val right) := by
  let slots := size sheet left right - 2
  have tall : 7 ≤ size sheet left right := high seven rel _
  let root : Tet (Fin 4 ⊕ Fin slots) := Sum.inl
  let extra := List.ofFn (Sum.inr : Fin slots → Fin 4 ⊕ Fin slots)
  obtain ⟨ball,⟨ready⟩,star,vertices⟩ := one_fan (root := root) sheet Sum.inl_injective ne extra
    (by simp [extra,root,List.mem_ofFn,Set.mem_range]) (List.nodup_ofFn_ofInjective Sum.inr_injective)
    (by simp only [extra,List.length_ofFn,slots]; omega)
    (by simp only [extra,List.length_ofFn,slots]; omega)
  have used : ∀ vertex, Used ball vertex := by
    intro vertex
    rw [vertices]
    rcases vertex with idx|idx
    · exact .inl ⟨_,rfl⟩
    exact .inr (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have sh := star.short (ready.oriented.qualified used) ready.long
  exact ⟨ready.stage used sh,ready.center used sh,ready.tag,ready.straight used sh,star⟩

end CFMP7.Combinatorics.StepTower.SeedStar
