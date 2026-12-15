import Lean_Code.Foundations.Combinatorics.SeedStar
import Lean_Code.Foundations.Shared.Paths
import Lean_Code.Foundations.Geometry.Rim

noncomputable section
namespace CFMP7.Combinatorics.StepTower.SeedStar
open Ball Flags Component Finset Expansion
open scoped Classical

variable {V T : Type} {D E : Ball.Complex V} {root cell : Tet V} {a b x y z src dst : V}

structure Double (D : Ball.Complex V) (a b x y : V) : Prop where
  first : Ball.inner D a b
  second : Ball.inner D x y
  apart : ∀ u v, (u = a ∨ u = b) → (v = x ∨ v = y) → u ≠ v
  center : ∃ root ∈ D.blocks, Set.range root = {a,b,x,y}
  cover : ∀ cell ∈ D.blocks, contains cell a b ∨ contains cell x y
  separate : ∀ vertex, face D a b vertex → face D x y vertex → False

theorem both (hr : root ∈ D.blocks) (support : Set.range root = {a,b,x,y})
    (hc : cell ∈ D.blocks) (one : contains cell a b) (other : contains cell x y) : cell = root := by
  apply same_block hr hc
  rw [support]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨one.1,one.2,other⟩

theorem grow (star : Single D a b) (hr : root ∈ D.blocks) (support : Set.range root = {a,b,x,y})
    (apart : ∀ u v, (u = a ∨ u = b) → (v = x ∨ v = y) → u ≠ v)
    (sub : D.blocks ⊆ E.blocks) (axis : Ball.inner E x y)
    (cover : ∀ cell ∈ E.blocks, cell ∈ D.blocks ∨ (contains cell x y ∧
      ∀ vertex ∈ Set.range cell, Used D vertex → vertex ∈ Set.range root)) : Double E a b x y := by
  have old (cell) (hc : cell ∈ E.blocks) (pair : contains cell a b) : cell ∈ D.blocks := by
    rcases cover _ hc with hm|hm
    · exact hm
    rw [both (sub hr) support hc pair hm.1]
    exact hr
  have inside : Ball.inner E a b := by
    refine ⟨star.axis.1,⟨root,sub hr,star.cover _ hr⟩,?_⟩
    rintro ⟨vertex,⟨ne,ha,hb,_⟩,cell,⟨hc,pair,hv⟩,uniq⟩
    have hm := old _ hc pair
    exact star.axis.2.2 ⟨vertex,⟨ne,ha,hb,cell,hm,pair,hv⟩,cell,⟨hm,pair,hv⟩,
      fun other hh => uniq other ⟨sub hh.1,hh.2⟩⟩
  refine ⟨inside,axis,apart,⟨root,sub hr,support⟩,fun cell hc =>
    (cover cell hc).imp (star.cover _) And.left,?_⟩
  rintro vertex ⟨_,ha,hb,first,hf,pair,hv⟩ ⟨_,hx,hy,second,hs,other,hw⟩
  have inRoot : vertex ∈ Set.range root := by
    rcases cover _ hs with hm|hm
    · rwa [star.opposite hr support hm other] at hw
    exact hm.2 _ hw ⟨_,old _ hf pair,hv⟩
  rw [support] at inRoot
  simp [ha.symm,hb.symm,hx.symm,hy.symm] at inRoot

namespace Double
variable (star : Double D a b x y)
include star

theorem swap : Double D x y a b := by
  obtain ⟨root,hr,he⟩ := star.center
  refine ⟨star.second,star.first,fun u v hu hv => (star.apart v u hv hu).symm,
    ⟨root,hr,?_⟩,fun _ hc => (star.cover _ hc).symm,fun _ hf hg => star.separate _ hg hf⟩
  rw [he]
  ext vertex
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem count (slice : Finset (Tet V)) (sub : slice ⊆ D.blocks)
    (keep : ∀ cell ∈ D.blocks, contains cell a b → contains cell x y → cell ∈ slice) :
    slice.card + 1 = (slice.filter fun cell => contains cell a b).card +
      (slice.filter fun cell => contains cell x y).card := by
  let first := slice.filter fun cell => contains cell a b
  let second := slice.filter fun cell => contains cell x y
  have union : first ∪ second = slice := by
    ext cell
    simp only [first,second,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun hc => (star.cover _ (sub hc)).imp
      (And.intro hc) (And.intro hc)⟩
  obtain ⟨root,hr,he⟩ := star.center
  have inter : first ∩ second = {root} := by
    ext cell
    simp only [first,second,mem_inter,mem_filter,mem_singleton]
    constructor
    · exact fun h => both hr he (sub h.1.1) h.1.2 h.2.2
    rintro rfl
    have main : contains cell a b := by simp [contains,he]
    have other : contains cell x y := by simp [contains,he]
    exact ⟨⟨keep _ hr main other,main⟩,keep _ hr main other,other⟩
  have eq := card_union_add_card_inter first second
  rw [union,inter,card_singleton] at eq
  exact eq

theorem card : D.blocks.card + 1 = valence D a b + valence D x y :=
  star.count _ Subset.rfl (fun _ hc _ _ => hc)

theorem only (hf : face D a b z) (hx : z ≠ x) (hy : z ≠ y)
    (hc : cell ∈ D.blocks) (hz : z ∈ Set.range cell) : contains cell a b :=
  (star.cover _ hc).resolve_right fun other =>
    star.separate _ hf ⟨star.second.1,hx.symm,hy.symm,cell,hc,other,hz⟩

variable [Fintype V]

theorem spokes (ok : Qualified D) (long : LongConstruction D)
    (hf : face D a b z) (hx : z ≠ x) (hy : z ≠ y) : Front D a z 2 ∧ Front D z b 2 := by
  have eq := fun {point} (hp : point = a ∨ point = b) =>
    spoke_count ok star.first hf (fun _ => star.only hf hx hy) hp
  exact ⟨front_of_count long hf.2.1 (by decide) (by decide) (eq (.inl rfl)),
    (front_of_count long hf.2.2.1 (by decide) (by decide) (eq (.inr rfl))).flip⟩

theorem waist (ok : Qualified D) (long : LongConstruction D)
    (hs : src = a ∨ src = b) (hd : dst = x ∨ dst = y) : Front D src dst 3 := by
  obtain ⟨root,hr,he⟩ := star.center
  have main : contains root a b := by simp [contains,he]
  have other : contains root x y := by simp [contains,he]
  have left (cell : Tet V) (pair : contains cell a b) : src ∈ Set.range cell := by
    rcases hs with rfl|rfl
    · exact pair.1
    exact pair.2
  have right (cell : Tet V) (pair : contains cell x y) : dst ∈ Set.range cell := by
    rcases hd with rfl|rfl
    · exact pair.1
    exact pair.2
  have firstFace : face D a b dst := ⟨star.first.1,star.apart _ _ (.inl rfl) hd,
    star.apart _ _ (.inr rfl) hd,root,hr,main,right _ other⟩
  have secondFace : face D x y src := ⟨star.second.1,(star.apart _ _ hs (.inl rfl)).symm,
    (star.apart _ _ hs (.inr rfl)).symm,root,hr,other,left _ main⟩
  let slice := D.blocks.filter fun cell => contains cell src dst
  have eq := star.count slice (filter_subset _ _) (fun _ hc hp hq =>
    mem_filter.mpr ⟨hc,left _ hp,right _ hq⟩)
  have one : (slice.filter fun cell => contains cell a b) = panels D a b dst := by
    ext cell
    simp only [slice,mem_filter,mem_panels]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,left _ h.2.1,h.2.2⟩,h.2.1⟩⟩
  have two' : (slice.filter fun cell => contains cell x y) = panels D x y src := by
    ext cell
    simp only [slice,mem_filter,mem_panels]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.1⟩,fun h => ⟨⟨h.1,h.2.2,right _ h.2.1⟩,h.2.1⟩⟩
  rw [one,two',two ok star.first firstFace,two ok star.second secondFace] at eq
  apply front_of_count long (star.apart _ _ hs hd) (by decide) (by decide)
  change slice.card = 3
  omega

theorem outside (ok : Qualified D) (hr : rim D src dst)
    (ha : src ≠ a) (hb : src ≠ b) (hx : src ≠ x) (hy : src ≠ y) : valence D src dst ≤ 2 := by
  by_cases hf : face D a b src
  · exact at_most_two ok star.first hr (fun _ hc pair => star.only hf hx hy hc pair.1)
  apply at_most_two ok star.second hr
  intro cell hc pair
  exact (star.cover _ hc).resolve_left fun main =>
    hf ⟨star.first.1,ha.symm,hb.symm,cell,hc,main,pair.1⟩

theorem at_axis (ok : Qualified D) (long : LongConstruction D) (hr : rim D src dst)
    (hs : src = a ∨ src = b) : valence D src dst ≤ 3 := by
  have off := (away star.first hr).resolve_left (by tauto)
  by_cases hd : dst = x ∨ dst = y
  · exact (star.waist ok long hs hd).2.le
  rw [Collar.reverse]
  exact (star.outside ok (rim_flip hr) off.1 off.2 (not_or.mp hd).1 (not_or.mp hd).2).trans (by decide)

theorem short (ok : Qualified D) (long : LongConstruction D) : Short D := by
  apply short_of_bound long
  intro left right hr
  by_cases ha : left = a ∨ left = b
  · exact star.at_axis ok long hr ha
  by_cases hx : left = x ∨ left = y
  · exact star.swap.at_axis ok long hr hx
  exact (star.outside ok hr (not_or.mp ha).1 (not_or.mp ha).2
    (not_or.mp hx).1 (not_or.mp hx).2).trans (by decide)

end Double

variable [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
attribute [local instance] Stage.finite Stage.live

theorem double (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (sheet : Sheet Q) (order : Fin 4 → Fin 4) (inj : Function.Injective order) :
    ∃ stage : Stage Q, ∃ base : stage.Cell, stage.tag base = sheet ∧ stage.verts base = base.val ∧
      Double stage.ball (base.val (order 0)) (base.val (order 1))
        (base.val (order 2)) (base.val (order 3)) := by
  let major := size sheet (order 0) (order 1) - 2
  let minor := size sheet (order 2) (order 3) - 2
  have tall : 7 ≤ size sheet (order 0) (order 1) := high seven rel _
  have wide : 7 ≤ size sheet (order 2) (order 3) := high seven rel _
  let Vertex := Fin 4 ⊕ Fin major ⊕ Fin minor
  let root : Tet Vertex := Sum.inl
  let first := List.ofFn (fun idx : Fin major => (Sum.inr (.inl idx) : Vertex))
  let second := List.ofFn (fun idx : Fin minor => (Sum.inr (.inr idx) : Vertex))
  have simple : Function.Injective root := Sum.inl_injective
  have ne := inj.ne (by decide : (0 : Fin 4) ≠ 1)
  obtain ⟨ball,⟨start⟩,star,used⟩ := one_fan sheet simple ne first
    (by simp [first,root,List.mem_ofFn,Set.mem_range])
    (List.nodup_ofFn_ofInjective (Sum.inr_injective.comp Sum.inl_injective))
    (by simp only [first,List.length_ofFn,major]; omega)
    (by simp only [first,List.length_ofFn,major]; omega)
  have support : Set.range root = {root (order 0),root (order 1),root (order 2),root (order 3)} := by
    rw [← (Finite.injective_iff_bijective.mp inj).2.range_comp root]
    ext vertex
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨idx,rfl⟩
      fin_cases idx <;> simp
    rintro (rfl|rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  have fresh : ∀ vertex ∈ second, ¬Used ball vertex := by
    intro vertex hv
    obtain ⟨idx,rfl⟩ := List.mem_ofFn.mp hv
    rw [used]
    rintro (⟨_,he⟩|hm)
    · cases he
    obtain ⟨_,he⟩ := List.mem_ofFn.mp hm
    cases Sum.inr.inj he
  obtain ⟨next,⟨ready⟩,sub,vertices,axis,cover⟩ := start.fill (inj.ne (by decide : (2 : Fin 4) ≠ 3))
    (fun _ => star.opposite start.mem support) second fresh
    (List.nodup_ofFn_ofInjective (Sum.inr_injective.comp Sum.inr_injective))
    (by simp only [second,List.length_ofFn,minor]; omega)
    (by simp only [second,List.length_ofFn,minor]; omega)
  have usedAll : ∀ vertex, Used next vertex := by
    intro vertex
    rw [vertices,used]
    rcases vertex with idx|idx|idx
    · exact .inl (.inl ⟨_,rfl⟩)
    · exact .inl (.inr (List.mem_ofFn.mpr ⟨idx,rfl⟩))
    exact .inr (List.mem_ofFn.mpr ⟨idx,rfl⟩)
  have stars := grow star start.mem support (by
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> exact (simple.comp inj).ne (by decide)) sub axis (by
      intro cell hc
      refine (cover _ hc).imp_right fun h => ⟨h.1,?_⟩
      intro vertex hv hu
      exact (h.2 vertex hv).resolve_right fun hm => fresh _ hm hu)
  have sh := stars.short (ready.oriented.qualified usedAll) ready.long
  exact ⟨ready.stage usedAll sh,ready.center usedAll sh,ready.tag,ready.straight usedAll sh,stars⟩

def AtPair (D : Ball.Complex V) (root : Tet V) (which : Pair) :=
  let frame := axes root which
  Double D (frame 0) (frame 1) (frame 2) (frame 3)

theorem AtPair.inside {which : Pair} (star : AtPair D root which) : Inside D root which.1 := by
  rcases which with ⟨idx,rev⟩
  unfold AtPair at star
  cases rev
  · exact ⟨star.first,star.second⟩
  exact ⟨star.second,star.first⟩

theorem AtPair.waists [Fintype V] {which : Pair} (star : AtPair D root which)
    (ok : Qualified D) (long : LongConstruction D) (idx : Fin 4) :
    Front D (waist (axes root which) idx).1 (waist (axes root which) idx).2 3 ∧
      active D (axes root which) idx = false := by
  unfold AtPair at star
  have hf : Front D (waist (axes root which) idx).1 (waist (axes root which) idx).2 3 := by
    apply star.waist ok long <;> fin_cases idx <;> simp [Ball.waist]
  exact ⟨hf,decide_eq_false (fun hi => hi.2.2 hf.1)⟩

theorem pair (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (sheet : Sheet Q) (which : Pair) :
    ∃ stage : Stage Q, ∃ base : stage.Cell, stage.tag base = sheet ∧ stage.verts base = base.val ∧
      Inside stage.ball base.val which.1 ∧ AtPair stage.ball base.val which := by
  obtain ⟨stage,base,tag,straight,stars⟩ := double seven rel sheet (axes id which)
    (Ball.axes_inj Function.injective_id which)
  have hp : AtPair stage.ball base.val which := by
    rw [AtPair,axes_comp]
    exact stars
  exact ⟨stage,base,tag,straight,hp.inside,hp⟩

end CFMP7.Combinatorics.StepTower.SeedStar
