import Lean_Code.Foundations.Combinatorics.PaintHinge
import Lean_Code.Foundations.Combinatorics.PaintMap
import Lean_Code.Foundations.Combinatorics.ShortCollar
import Lean_Code.Foundations.Combinatorics.WindowMap

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Finset Winding.Relative Component
open scoped Classical
variable {T V U : Type} {Q : Pairing T} {D E : Ball.Complex V}
  {t w : Tet V} {a b x y : V}

theorem seam_edge {left right : Dye T V} (seam : Dye.Seam Q left right a b x)
    (ne : left.num a ≠ left.num b) : left.edge Q a b = right.edge Q a b := by
  obtain ⟨src,dst,hm,he⟩ := seam
  obtain ⟨ha,ea⟩ := he a (by simp)
  obtain ⟨hb,eb⟩ := he b (by simp)
  have cross := (Glue.edgeMap (edge_connected Q)).across left.tag src _ _ ha hb ne
  unfold Dye.edge
  rw [ea,eb,← show (Q.mate (left.tag,src)).1 = right.tag from congrArg Prod.fst hm]
  exact cross

variable [Fintype T]

def target (Q : Pairing T) (axis : Edge (restricted Q)) :=
  degree (edge Q) ((Component.mark Q).projEdge axis)

theorem high {P : Realization.Pairing T} (seven : Spec.Seven P)
    (rel : Relabel P (Glue.pairing Q)) (axis : Edge (restricted Q)) : 7 ≤ target Q axis := by
  obtain ⟨base,he⟩ := (Oriented.equiv Q).surjective ((Component.mark Q).projEdge axis)
  obtain ⟨old,rfl⟩ := rel.equiv.surjective base
  unfold target
  rw [← he,← Oriented.degree_eq,rel.degree_eq]
  exact seven old

def Exact (paint : Paint (restricted Q) D) :=
  ∀ x y, Ball.inner D x y → ∃ axis, valence D x y = target Q axis ∧
    ∀ t ∈ D.blocks, contains t x y → (paint.dye t).edge (restricted Q) x y = axis

theorem Exact.agree {paint : Paint (restricted Q) D} (valid : Exact paint)
    (shell : Shellable D) (ht : t ∈ D.blocks) (hw : w ∈ D.blocks)
    (ne : x ≠ y) (ct : contains t x y) (cw : contains w x y) :
    (paint.dye t).edge (restricted Q) x y = (paint.dye w).edge (restricted Q) x y := by
  by_cases hr : rim D x y
  · obtain ⟨_,_,_,⟨path⟩⟩ := shell.path _ _ hr
    exact (path.edge_same paint ht ct).trans (path.edge_same paint hw cw).symm
  obtain ⟨_,_,he⟩ := valid x y ⟨ne,⟨t,ht,ct⟩,hr⟩
  exact (he t ht ct).trans (he w hw cw).symm

theorem Exact.embed [Nonempty V] {paint : Paint (restricted Q) D} (valid : Exact paint)
    (inc : V ↪ U) : Exact (paint.enlarge inc) := by
  rintro _ _ ⟨ne,⟨_,ht,⟨⟨left,rfl⟩,⟨right,rfl⟩⟩⟩,hn⟩
  obtain ⟨src,hs,rfl⟩ := mem_image.mp ht
  have hi : Ball.inner D (src left) (src right) := by
    refine ⟨fun he => ne (congrArg inc he),⟨_,hs,⟨left,rfl⟩,⟨right,rfl⟩⟩,?_⟩
    rintro ⟨_,ho⟩
    exact hn ⟨_,outer_embed inc ho⟩
  obtain ⟨axis,hv,he⟩ := valid _ _ hi
  refine ⟨axis,(valence_enlarge inc D _ _).trans hv,?_⟩
  intro dst hd hc
  obtain ⟨src',hs',rfl⟩ := mem_image.mp hd
  unfold Dye.edge
  simp only [Function.comp_apply,Paint.tag_enlarge,Paint.num_enlarge]
  exact he _ hs' ((contains_embed inc _ _ _).mp hc)

theorem inherited {paint : Paint (restricted Q) D} {next : Paint (restricted Q) E}
    {c d : V} (step : Step D E t a b c d) (same : paint.same next)
    (valid : Exact paint) (hi : Ball.inner D x y) :
    ∃ axis, valence E x y = target Q axis ∧
      ∀ w ∈ E.blocks, contains w x y → (next.dye w).edge (restricted Q) x y = axis := by
  obtain ⟨axis,hv,he⟩ := valid _ _ hi
  refine ⟨axis,(ShellDegree.preserved step hi).2.trans hv,?_⟩
  intro src hs hc
  rw [step.blocks,mem_insert] at hs
  have ho := hs.resolve_left (by rintro rfl; exact (step.inner_up hi).1 hc)
  rw [← same _ ho]
  exact he _ ho hc

theorem exact_hinge {paint : Paint (restricted Q) D} {next : Paint (restricted Q) E}
    {count : ℕ} (path : AxisPath D a b x y count)
    (fresh : ∀ w ∈ D.blocks, ¬ contains w x y)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,x,y})
    (same : paint.same next) (valid : Exact paint)
    (num : count+2 = target Q (path.axis paint)) : Exact next := by
  have step := Step.hinge path.left path.right fresh hb hr (path.inner_after fresh hb hr)
  have hv : valence E a b = target Q (path.axis paint) := by
    have hd : valence D a b = count+1 := path.c.degree path.chain path.allSeg
    rw [ShellDegree.sealed_degree step,hd]
    exact num
  have he (src) (hs : src ∈ E.blocks) (hc : contains src a b) :
      (next.dye src).edge (restricted Q) a b = path.axis paint := by
    rw [hb,mem_insert] at hs
    rcases hs with rfl|hs
    · have ht : src ∈ E.blocks := by rw [hb]; simp
      have hw := path.mem 0
      have hh := next.across _ (step.sub hw) _ ht (ne_of_mem_of_not_mem hw step.fresh)
        _ _ _ (step.face_up path.left.1) path.start ⟨hc,by rw [hr]; simp⟩
      rw [← same _ hw] at hh
      exact (seam_edge hh ((paint.inj _ hw).ne path.start.1.1 path.start.1.2 path.c.axis)).symm
    rw [← same _ hs]
    exact path.edge_same paint hs hc
  intro left right hi
  by_cases hc : contains t left right
  · rcases ShellDegree.new_edge step fresh path.right.1.2.1 path.right.1.2.2.1 hi hc with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,hv,he⟩
    · refine ⟨_,Collar.reverse.trans hv,fun src hs hp => ?_⟩
      rw [Dye.edge_symm]
      exact he src hs ⟨hp.2,hp.1⟩
  exact inherited step same valid (ShellDegree.inner_before step hi hc)

theorem extend {rule : V → V → ℕ → Prop} (trace : Added rule D E)
    (paint : Paint (restricted Q) D) (valid : Exact paint)
    (read : ∀ a b count, rule a b count → ∃ t ∈ D.blocks, contains t a b ∧
      count = target Q ((paint.dye t).edge (restricted Q) a b)) :
    ∃ next : Paint (restricted Q) E, paint.same next ∧ Exact next := by
  induction trace with
  | refl => exact ⟨paint,fun _ _ => rfl,valid⟩
  | cap prev ho fresh hb hr ih =>
    obtain ⟨mid,old,exactMid⟩ := ih
    obtain ⟨next,same⟩ := mid.cap ho fresh hb hr
    have step := Step.cap ho fresh hb hr
    exact ⟨next,fun src hs => (old _ hs).trans (same _ (prev.sub hs)),
      fun _ _ hi => inherited step same exactMid (ShellDegree.cap_inner step fresh hi)⟩
  | hinge prev path fresh hb hr rule' ih =>
    obtain ⟨mid,old,exactMid⟩ := ih
    obtain ⟨src,hs,hc,num⟩ := read _ _ _ rule'
    rw [old src hs,path.edge_same mid (prev.sub hs) hc] at num
    obtain ⟨next,same⟩ := mid.hinge path fresh hb hr (by
      intro flag he
      rw [num,← he]
      exact unbranched Q flag)
    exact ⟨next,fun src hs => (old _ hs).trans (same _ (prev.sub hs)),
      exact_hinge path fresh hb hr same exactMid num⟩

open Expansion

structure Stage (Q : Pairing T) where
  V : Type
  finite : Fintype V
  live : Nonempty V
  code : V ↪ ℕ
  ball : Ball.Complex V
  oriented : OrientedConstruction ball
  long : LongConstruction ball
  used : ∀ point, Used ball point
  short : @Short V ball
  paint : Paint (restricted Q) ball
  valid : Exact paint

attribute [local instance] Stage.finite Stage.live

namespace Stage
variable (src dst : Stage Q)

theorem ok : Qualified src.ball := src.oriented.qualified src.used
theorem shell : Shellable src.ball := src.long.shell

def Grows : Prop := ∃ inc : src.V ↪ dst.V,
  (∀ point, dst.code (inc point) = src.code point) ∧
  (enlarge inc src.ball).blocks ⊆ dst.ball.blocks ∧
  (src.paint.enlarge inc).same dst.paint ∧
  ∀ left right, ¬rim dst.ball (inc left) (inc right)

omit [Fintype T] in
theorem codes [Fintype V] [Fintype U] (code : V ↪ ℕ) :
    ∃ inc : V ⊕ U ↪ ℕ, ∀ point, inc (.inl point) = code point := by
  let bound := univ.sup code
  let extra := fun point : U => bound + 1 + (Fintype.equivFin U point).val
  have apart (left : V) (right : U) : code left ≠ extra right := by
    have hl : code left ≤ bound := le_sup (f := code) (mem_univ left)
    unfold extra
    omega
  refine ⟨⟨Sum.elim code extra,?_⟩,fun _ => rfl⟩
  rintro (left|left) (right|right) he
  · exact congrArg Sum.inl (code.injective he)
  · exact (apart _ _ he).elim
  · exact (apart _ _ he.symm).elim
  · exact congrArg Sum.inr ((Fintype.equivFin U).injective (Fin.ext (Nat.add_left_cancel he)))

theorem advance_layer (large : ∀ axis, 7 ≤ target Q axis) :
    ∃ (dst : Stage Q) (inc : src.V ↪ dst.V)
      (layer : Collar (enlarge inc src.ball) (F src.ball) (I src.ball)),
      (∀ point, dst.code (inc point) = src.code point) ∧
      (src.paint.enlarge inc).same dst.paint ∧ layer.Full ∧ layer.Done dst.ball ∧
      (∀ idx, layer.a idx = inc (A idx)) ∧ ∀ idx, layer.b idx = inc (Expansion.B idx) := by
  let deg := fun idx : I src.ball => target Q ((path src.short idx).axis src.paint)
  have tall : ∀ idx, 7 ≤ deg idx := fun _ => large _
  let inc := up src.ball deg (K src.short)
  let layer := collar src.short deg tall
  obtain ⟨newBall,done,usedAll,_⟩ := Expansion.finish src.short deg tall src.oriented src.long src.used
  have read : ∀ left right count, (∃ idx, left = layer.a idx ∧ right = layer.b idx ∧
      count = layer.degree idx) → ∃ cell ∈ (enlarge inc src.ball).blocks, contains cell left right ∧
      count = target Q (((src.paint.enlarge inc).dye cell).edge (restricted Q) left right) := by
    rintro _ _ _ ⟨idx,rfl,rfl,rfl⟩
    let fan := path src.short idx
    refine ⟨_,in_enlarge inc (fan.mem 0),(contains_embed inc _ _ _).mpr fan.start.1,?_⟩
    change deg idx = target Q (((src.paint.enlarge inc).dye (inc ∘ fan.sel 0)).edge
      (restricted Q) (inc (A idx)) (inc (Expansion.B idx)))
    rw [Dye.edge,Paint.tag_enlarge,Paint.num_enlarge,Paint.num_enlarge]
    rfl
  obtain ⟨paint,same,valid⟩ := extend done.trace (src.paint.enlarge inc) (src.valid.embed inc) read
  obtain ⟨code,keep⟩ : ∃ code : Vertices src.ball deg (K src.short) ↪ ℕ,
      ∀ point, code (inc point) = src.code point := codes src.code
  have full := Expansion.full src.short deg tall
  refine ⟨⟨_,inferInstance,⟨inc (Classical.arbitrary _)⟩,code,newBall,done.oriented,done.long,
    usedAll,layer.next_short full done,paint,valid⟩,inc,layer,keep,same,full,done,
    fun _ => rfl,fun _ => rfl⟩

theorem advance (large : ∀ axis, 7 ≤ target Q axis) : ∃ dst : Stage Q, src.Grows dst := by
  obtain ⟨dst,inc,layer,keep,same,full,done,_,_⟩ := src.advance_layer large
  refine ⟨dst,inc,keep,done.sub,same,?_⟩
  exact fun left right hr => layer.no_old full done hr
    ((used_iff inc).mpr ⟨left,src.used left,rfl⟩) ((used_iff inc).mpr ⟨right,src.used right,rfl⟩)

def initial : Ball.Complex (Fin 4) where
  blocks := {id}
  simple := by simp [Function.injective_id]
  once := by simp

theorem start_single (anchor : Sheet Q) : ∃ src : Stage Q,
    ∃ cell ∈ src.ball.blocks, (src.paint.dye cell).tag = anchor ∧ src.ball.blocks = {cell} := by
  have hb : initial.blocks = {id} := rfl
  have sh : Short initial := by
    intro left right hr
    obtain ⟨_,_,count,⟨fan⟩⟩ := (Shellable.single hb).path _ _ hr
    have hv : valence initial left right = count+1 := fan.c.degree fan.chain fan.allSeg
    have bound : valence initial left right ≤ 1 :=
      (card_filter_le _ _).trans (by simp [hb])
    exact ⟨_,_,_,by omega,⟨fan⟩⟩
  let paint := Paint.single (restricted Q) hb anchor
  have valid : Exact paint := by
    intro left right hi
    have large := (LongConstruction.single hb).high _ _ hi
    have bound : valence initial left right ≤ 1 :=
      (card_filter_le _ _).trans (by simp [hb])
    omega
  have usedAll : ∀ point, Used initial point := fun point => ⟨id,by simp [hb],point,rfl⟩
  exact ⟨⟨Fin 4,inferInstance,inferInstance,⟨Fin.val,Fin.val_injective⟩,initial,.single hb,
    .single hb,usedAll,sh,paint,valid⟩,id,mem_singleton_self _,rfl,hb⟩

theorem start (anchor : Sheet Q) : ∃ src : Stage Q,
    ∃ cell ∈ src.ball.blocks, (src.paint.dye cell).tag = anchor := by
  obtain ⟨src,cell,hc,he,_⟩ := start_single anchor
  exact ⟨src,cell,hc,he⟩

end Stage
end CFMP7.Combinatorics.StepTower
