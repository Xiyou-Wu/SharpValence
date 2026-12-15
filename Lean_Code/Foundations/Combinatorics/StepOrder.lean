import Lean_Code.Foundations.Combinatorics.StepChain

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Component Finset Equiv
open scoped Classical

structure EvenOrder (V : Type) where
  perm : Tet V → Perm (Fin 4)
  even : ∀ cell, Perm.sign (perm cell) = 1

namespace EvenOrder
variable {V : Type} {D E : Ball.Complex V} {cell : Tet V} {x y z : V} (ord : EvenOrder V)

def block (cell : Tet V) : Tet V := cell ∘ ord.perm cell

theorem support (cell : Tet V) : Set.range (ord.block cell) = Set.range cell :=
  (ord.perm cell).surjective.range_comp _

theorem pair (cell : Tet V) : contains (ord.block cell) x y ↔ contains cell x y := by
  rw [contains,ord.support]; rfl

theorem inj (D : Ball.Complex V) : Set.InjOn ord.block ↑D.blocks := by
  intro left hl right hr he
  apply D.once _ hl _ hr
  rw [← ord.support left,he,ord.support]

def copy (D : Ball.Complex V) : Ball.Complex V where
  blocks := D.blocks.image ord.block
  simple := by
    intro dst hd
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
    exact (D.simple _ hs).comp (ord.perm src).injective
  once := by
    intro first hf second hs eq
    obtain ⟨left,hl,rfl⟩ := mem_image.mp hf
    obtain ⟨right,hr,rfl⟩ := mem_image.mp hs
    rw [ord.support,ord.support] at eq
    rw [D.once _ hl _ hr eq]

theorem mem (hc : cell ∈ D.blocks) : ord.block cell ∈ (ord.copy D).blocks := mem_image_of_mem _ hc

theorem face_iff : face (ord.copy D) x y z ↔ face D x y z := by
  simp [face,copy,contains,ord.support,-Set.mem_range]

theorem outer_iff : outer (ord.copy D) x y z ↔ outer D x y z := by
  rw [outer,outer,ord.face_iff]
  apply and_congr_right
  intro hf
  constructor
  · rintro ⟨dst,⟨hd,hc,hz⟩,hu⟩
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
    rw [ord.pair] at hc
    rw [ord.support] at hz
    refine ⟨src,⟨hs,hc,hz⟩,?_⟩
    rintro other ⟨ho,hh,hm⟩
    exact ord.inj D ho hs (hu _ ⟨ord.mem ho,(ord.pair _).mpr hh,by rw [ord.support]; exact hm⟩)
  · rintro ⟨src,⟨hs,hc,hz⟩,hu⟩
    refine ⟨_,⟨ord.mem hs,(ord.pair _).mpr hc,by rw [ord.support]; exact hz⟩,?_⟩
    rintro other ⟨ho,hh,hm⟩
    obtain ⟨prev,hp,rfl⟩ := mem_image.mp ho
    rw [ord.support] at hm
    exact congrArg ord.block (hu _ ⟨hp,(ord.pair _).mp hh,hm⟩)

theorem inner_iff : Ball.inner (ord.copy D) x y ↔ Ball.inner D x y := by
  have edgeEq : (∃ cell ∈ (ord.copy D).blocks, contains cell x y) ↔
      ∃ cell ∈ D.blocks, contains cell x y := by simp [copy,ord.pair]
  simp only [Ball.inner,edgeEq,rim,ord.outer_iff]

theorem degree_eq : valence (ord.copy D) x y = valence D x y := by
  unfold valence
  rw [show (ord.copy D).blocks = D.blocks.image ord.block from rfl,filter_image]
  simp only [ord.pair]
  exact card_image_iff.mpr ((ord.inj D).mono (by intro src hs; exact (mem_filter.mp hs).1))

theorem orientation (ho : Ball.oriented (ord.block cell) x y z) : Ball.oriented cell x y z := by
  obtain ⟨perm,even,he⟩ := ho
  exact ⟨ord.perm cell * perm,by rw [map_mul,ord.even,even,one_mul],he⟩

theorem qualified [Fintype V] (hq : Qualified D) : Qualified (ord.copy D) := by
  have hb : body (ord.copy D) = body D := by
    ext point
    simp [body,copy,ord.support,-Set.mem_range]
  refine ⟨by rw [hb]; exact hq.1,?_,?_,?_⟩
  · intro point
    simp only [ord.outer_iff]
    exact hq.2.1 point
  · intro left hl right hr ne _ _ _ hx hy
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hl
    obtain ⟨dst,hd,rfl⟩ := mem_image.mp hr
    exact hq.2.2.1 _ hs _ hd (fun he => ne (congrArg ord.block he)) _ _ _
      (ord.orientation hx) (ord.orientation hy)
  · intro left right hi
    rw [ord.degree_eq]
    exact hq.2.2.2 _ _ (ord.inner_iff.mp hi)

theorem insert_eq (hb : E.blocks = insert cell D.blocks) :
    (ord.copy E).blocks = insert (ord.block cell) (ord.copy D).blocks := by simp [copy,hb]

theorem shell (hs : Shellable D) : Shellable (ord.copy D) := by
  induction hs with
  | @single D cell hb => exact .single (t := ord.block cell) (by simp [copy,hb])
  | cap _ ho fresh hb hr ih =>
    refine .cap ih (ord.outer_iff.mpr ho) ?_ (ord.insert_eq hb) ((ord.support _).trans hr)
    intro dst hd
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
    rw [ord.support]
    exact fresh _ hs
  | hinge _ ho hp fresh hb hr hi ih =>
    refine .hinge ih (ord.outer_iff.mpr ho) (ord.outer_iff.mpr hp) ?_ (ord.insert_eq hb)
      ((ord.support _).trans hr) (ord.inner_iff.mpr hi)
    intro dst hd
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
    rw [ord.pair]
    exact fresh _ hs

end EvenOrder

namespace Stage
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
  (src : Stage Q) (rel : Relabel P (Glue.pairing Q))

def requested (cell : src.Cell) :=
  (src.numbering cell).symm * rel.σ ((Component.mark Q).label (src.tag cell))

def ordered : { ord : EvenOrder src.V // ∀ cell : src.Cell,
    src.verts cell ∘ rel.σ ((Component.mark Q).label (src.tag cell)) = ord.block cell.val ∨
    src.verts cell ∘ rel.σ ((Component.mark Q).label (src.tag cell)) = ord.block cell.val ∘ swap 0 1 } := by
  let desired := fun cell : Tet src.V => if hc : cell ∈ src.ball.blocks then
    src.requested rel ⟨cell,hc⟩ else 1
  let perm := fun cell => if Perm.sign (desired cell) = 1 then desired cell else desired cell * swap 0 1
  have even (cell) : Perm.sign (perm cell) = 1 := by
    unfold perm
    split
    · assumption
    · rename_i hn
      rw [map_mul,(Int.units_eq_one_or _).resolve_left hn,Perm.sign_swap (by decide),neg_mul_neg,one_mul]
  refine ⟨⟨perm,even⟩,fun cell => ?_⟩
  have eq : desired cell.val = src.requested rel cell := dif_pos cell.property
  change cell.val ∘ src.requested rel cell = cell.val ∘ perm cell.val ∨
    cell.val ∘ src.requested rel cell = (cell.val ∘ perm cell.val) ∘ swap 0 1
  unfold perm
  rw [eq]
  split
  · exact .inl rfl
  · right
    funext idx
    simp

def layout : EvenOrder src.V := (src.ordered rel).val

theorem layout_perm (cell : src.Cell) :
    (src.layout rel).perm cell.val = if Perm.sign (src.requested rel cell) = 1 then
      src.requested rel cell else src.requested rel cell * swap 0 1 := by
  simp only [layout,ordered,dif_pos cell.property]

theorem Link.block_lift {src dst : Stage Q} (link : Link src dst) (cell : src.Cell) :
    (dst.layout rel).block (link.lift cell).val = link.inc ∘ (src.layout rel).block cell.val := by
  have numEq : dst.numbering (link.lift cell) = src.numbering cell := by
    apply Equiv.ext
    intro idx
    exact link.num_eq cell.property (cell.val idx)
  have req : dst.requested rel (link.lift cell) = src.requested rel cell := by
    rw [requested,numEq,link.tag_lift]; rfl
  rw [EvenOrder.block,EvenOrder.block,dst.layout_perm,src.layout_perm,req]
  rfl

def level : Assembly.Level := ⟨src.V,src.finite,(src.layout rel).copy src.ball,
  (src.layout rel).qualified src.ok⟩

theorem level_shell : Shellable (src.level rel).ball := (src.layout rel).shell src.shell

end Stage
end CFMP7.Combinatorics.StepTower
