import Lean_Code.Foundations.Combinatorics.StepPaint
import Lean_Code.Foundations.Combinatorics.SurfaceCard

noncomputable section
namespace CFMP7.Combinatorics.Collar
open Ball AxisPath Finset
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {left right point : V} {idx : I}
variable (roof : Collar D F I)

theorem piece_ends {start stop : V} {support : Set V} {chain : List V}
    (mem : support ∈ pieces left right start stop chain) : left ∈ support ∧ right ∈ support := by
  induction chain generalizing stop with
  | nil => simp only [pieces,Set.mem_singleton_iff] at mem; rw [mem]; simp
  | cons head tail ih =>
    rw [pieces,Set.mem_insert_iff] at mem
    rcases mem with he|hnext
    · rw [he]; simp
    exact ih hnext

theorem private_two (done : roof.Done E) (mem : point ∈ roof.L idx) (other : V) :
    valence E point other ≤ 2 := by
  have fresh := roof.fresh idx point mem
  have apart := roof.apart idx point mem
  obtain ⟨one,two,pair⟩ := at_private (a := roof.a idx) (b := roof.b idx) (v := point)
    (fun he => fresh (he.symm ▸ (roof.p idx).existing.1))
    (fun he => fresh (he.symm ▸ (roof.p idx).existing.2.1)) (apart (roof.f idx)) (apart (roof.g idx))
    (roof.distinct idx) mem
  let incident := E.blocks.filter fun cell => contains cell point other
  have inj : Set.InjOn (fun cell => Set.range cell) (↑incident : Set (Tet V)) := by
    intro first hf second hs
    exact E.once first (mem_filter.mp hf).1 second (mem_filter.mp hs).1
  have sub : incident.image Set.range ⊆ {one,two} := by
    intro support hit
    obtain ⟨cell,hc,rfl⟩ := mem_image.mp hit
    obtain ⟨hb,hm⟩ := mem_filter.mp hc
    rw [mem_insert, mem_singleton]
    exact pair _ (roof.private_only done mem hb hm.1) hm.1
  change incident.card ≤ 2
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem private_face (done : roof.Done E) (mem : point ∈ roof.L idx) :
    face E (roof.a idx) (roof.b idx) point := by
  obtain ⟨cell,hc,hp⟩ := (done.used point).mpr (Or.inr (Or.inr ⟨idx,mem⟩))
  have fresh := roof.fresh idx point mem
  exact ⟨(done.filled idx).1.1,fun he => fresh (he ▸ (roof.p idx).existing.1),
    fun he => fresh (he ▸ (roof.p idx).existing.2.1),cell,hc,
    piece_ends (roof.private_only done mem hc hp),hp⟩

theorem tip_face (done : roof.Done E) {side : F} {corner : V}
    (ends : roof.r.base side = {roof.a idx, roof.b idx, corner}) :
    face E (roof.a idx) (roof.b idx) (roof.r.d side) := by
  obtain ⟨cell,hc,eq⟩ := done.has side
  have ne := roof.tip_neq idx side
  refine ⟨(done.filled idx).1.1,ne.1.symm,ne.2.1.symm,cell,hc,?_⟩
  simp [contains,eq,roof.r.mem_cap,ends]

theorem other_block (inside : inner E left right) (tri : face E left right point)
    {cell : Tet V} (hc : cell ∈ E.blocks) (ends : contains cell left right)
    (hit : point ∈ Set.range cell) :
    ∃ second ∈ E.blocks, contains second left right ∧ point ∈ Set.range second ∧ second ≠ cell := by
  by_contra! bad
  exact inside.2.2 ⟨point,tri,cell,⟨hc,ends,hit⟩,fun other ho => bad _ ho.1 ho.2.1 ho.2.2⟩

theorem private_price (done : roof.Done E) (mem : point ∈ roof.L idx)
    (endpoint : left = roof.a idx ∨ left = roof.b idx) :
    rim E left point ∧ valence E left point = 2 := by
  have tri := roof.private_face done mem
  obtain ⟨cell,hc,ends,hit⟩ := tri.2.2.2
  obtain ⟨second,hs,es,ps,ne⟩ := other_block (done.filled idx).1 tri hc ends hit
  have chooseEnd : ∀ block : Tet V, contains block (roof.a idx) (roof.b idx) → left ∈ Set.range block :=
    fun _ both => endpoint.elim (fun he => he.symm ▸ both.1) (fun he => he.symm ▸ both.2)
  have high : valence E left point ≤ 2 := reverse.trans_le (roof.private_two done mem left)
  have low : 2 ≤ valence E left point := by
    have sub : ({second,cell} : Finset (Tet V)) ⊆ E.blocks.filter (fun block => contains block left point) := by
      intro block hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact mem_filter.mpr ⟨hs,chooseEnd _ es,ps⟩
      exact mem_filter.mpr ⟨hc,chooseEnd _ ends,hit⟩
    simpa [valence,ne] using card_le_card sub
  refine ⟨?_,le_antisymm high low⟩
  by_contra notRim
  have neq : left ≠ point := endpoint.elim (fun he => he.symm ▸ tri.2.1) (fun he => he.symm ▸ tri.2.2.1)
  have := done.long.high left point ⟨neq,⟨cell,hc,chooseEnd _ ends,hit⟩,notRim⟩
  omega

theorem tip_price_le (done : roof.Done E) {side : F} (mem : left ∈ roof.r.base side) :
    rim E left (roof.r.d side) ∧ valence E left (roof.r.d side) ≤ 3 := by
  have used := roof.r.used mem
  have bound : valence E left (roof.r.d side) ≤ 3 := reverse.trans_le (roof.tip_short done side used)
  refine ⟨?_,bound⟩
  by_contra notRim
  obtain ⟨cell,hc,he⟩ := done.has side
  have ends : contains cell left (roof.r.d side) := by simp [contains,he,roof.r.mem_cap,mem]
  have := done.long.high _ _ ⟨fun eq => roof.r.fresh _ (eq ▸ used),⟨cell,hc,ends⟩,notRim⟩
  omega

open Winding.Radii.Count in
theorem block_maximal {first second : Tet V} (hf : first ∈ E.blocks) (hs : second ∈ E.blocks)
    (sub : Set.range first ⊆ Set.range second) : first = second := by
  have inc : verts first ⊆ verts second := fun _ hm => vmem.mpr (sub (vmem.mp hm))
  have eq := eq_of_subset_of_card_le inc (by rw [vcard (E.simple _ hs),vcard (E.simple _ hf)])
  apply E.once first hf second hs
  ext point
  rw [← vmem,← vmem,eq]

theorem tip_price (full : roof.Full) (done : roof.Done E) {side : F} (mem : left ∈ roof.r.base side) :
    rim E left (roof.r.d side) ∧ valence E left (roof.r.d side) = 3 := by
  obtain ⟨onRim,bound⟩ := roof.tip_price_le done mem
  obtain ⟨first,hf,base⟩ := done.has side
  have pt : roof.r.d side ∈ Set.range first := by simp [base,roof.r.mem_cap]
  have old : roof.r.base side ⊆ Set.range first := fun _ hit => base.symm ▸ (roof.r.mem_cap _ _).mpr (.inl hit)
  have anchor := old mem
  obtain ⟨aux,last,ha,hl,shape⟩ : ∃ aux last, left ≠ aux ∧ left ≠ last ∧
      roof.r.base side = {left,aux,last} := by
    obtain ⟨ab,ac,bc,_⟩ := (roof.r.face side).1
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,_,ab,ac,rfl⟩
    · exact ⟨_,_,ab.symm,bc,by ext; simp [Roof.base]; tauto⟩
    exact ⟨_,_,ac.symm,bc.symm,by ext; simp [Roof.base]; tauto⟩
  have alt (right : V) (hr : right ∈ roof.r.base side) (ne : left ≠ right) :
      ∃ second ∈ E.blocks, contains second left right ∧ roof.r.d side ∈ Set.range second ∧ second ≠ first := by
    have ends : contains first left right := ⟨anchor,old hr⟩
    have inside : inner E left right := ⟨ne,⟨first,hf,ends⟩,fun hrim =>
      roof.no_old full done hrim (roof.r.used mem) (roof.r.used hr)⟩
    have distinct {vertex} (hv : vertex ∈ roof.r.base side) : vertex ≠ roof.r.d side :=
      fun he => roof.r.fresh _ (he ▸ roof.r.used hv)
    exact other_block inside ⟨ne,distinct mem,distinct hr,first,hf,ends,pt⟩ hf ends pt
  obtain ⟨second,hs,es,ps,ds⟩ := alt aux (by rw [shape]; simp) ha
  obtain ⟨third,ht,et,pt',dt⟩ := alt last (by rw [shape]; simp) hl
  have ne : third ≠ second := by
    intro he
    subst third
    apply ds
    symm
    apply block_maximal hf hs
    intro point hit
    rw [base,roof.r.mem_cap,shape] at hit
    rcases hit with (rfl|rfl|rfl)|rfl
    · exact es.1
    · exact es.2
    · exact et.2
    exact ps
  have sub : ({third,second,first} : Finset (Tet V)) ⊆ E.blocks.filter
      (fun block => contains block left (roof.r.d side)) := by
    intro block hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ht,et.1,pt'⟩
    · exact mem_filter.mpr ⟨hs,es.1,ps⟩
    exact mem_filter.mpr ⟨hf,anchor,pt⟩
  exact ⟨onRim,le_antisymm bound (by simpa [valence,ds,dt,ne] using card_le_card sub)⟩

end CFMP7.Combinatorics.Collar
