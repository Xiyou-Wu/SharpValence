import Lean_Code.Foundations.Combinatorics.ShortCollar

noncomputable section
namespace CFMP7.Combinatorics.Collar
open Ball AxisPath
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}
variable {start stop first second point other : V} {chain : List V}

def PortAdj (chain : List V) (first second : V) : Prop :=
  [first,second] <:+: chain ∨ [second,first] <:+: chain

namespace PortAdj

theorem symm (edge : PortAdj chain first second) : PortAdj chain second first := Or.symm edge

theorem left (edge : PortAdj chain first second) : first ∈ chain :=
  edge.elim (fun sub => sub.subset (by simp)) (fun sub => sub.subset (by simp))

theorem right (edge : PortAdj chain first second) : second ∈ chain := edge.symm.left

theorem ne (edge : PortAdj chain first second) (simple : chain.Nodup) : first ≠ second := by
  rintro rfl
  have sub : [first,first] <:+: chain := edge.elim id id
  simpa using simple.sublist sub.sublist

theorem reverse_iff : PortAdj chain.reverse first second ↔ PortAdj chain first second := by
  have flip (path : List V) (edge : PortAdj path first second) :
      PortAdj path.reverse first second :=
    edge.elim (fun sub => .inr sub.reverse) (fun sub => .inl sub.reverse)
  exact ⟨fun edge => by simpa using flip _ edge,flip _⟩

theorem cons : PortAdj (start :: stop :: chain) first second ↔
    (first = start ∧ second = stop) ∨ (first = stop ∧ second = start) ∨
    PortAdj (stop :: chain) first second := by
  unfold PortAdj
  rw [List.infix_cons_iff,List.infix_cons_iff (a := start) (l₁ := [second,first])]
  simp only [List.cons_prefix_cons,List.nil_prefix,and_true]
  tauto

theorem head (simple : (start :: stop :: chain).Nodup) :
    PortAdj (start :: stop :: chain) start other ↔ other = stop := by
  have fresh := (List.nodup_cons.mp simple).1
  have diff : start ≠ stop := fun eq => fresh (by simp [eq])
  rw [cons]
  exact ⟨fun hit => hit.elim And.right (fun rest => rest.elim
    (fun eq => (diff eq.1).elim) (fun edge => (fresh edge.left).elim)),
    fun eq => .inl ⟨rfl,eq⟩⟩

theorem around (before after : List V)
    (simple : (start :: ((before ++ point :: after) ++ [stop])).Nodup) :
    before.getLast?.getD start ≠ after.head?.getD stop ∧
    ∀ other, PortAdj (start :: ((before ++ point :: after) ++ [stop])) point other ↔
      other = before.getLast?.getD start ∨ other = after.head?.getD stop := by
  induction before generalizing start with
  | nil =>
    simp only [List.nil_append,List.cons_append] at simple ⊢
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp simple
    obtain ⟨diff,notIn⟩ := not_or.mp (List.mem_cons.not.mp fresh)
    have next : after.head?.getD stop ∈ after ++ [stop] := by cases after <;> simp
    refine ⟨?_,fun other => ?_⟩
    · change start ≠ after.head?.getD stop
      exact fun eq => notIn (eq.symm ▸ next)
    have back : PortAdj (point :: (after ++ [stop])) point other ↔
        other = after.head?.getD stop := by
      cases after <;> exact head tail
    rw [cons,back]
    simp [Ne.symm diff]
  | cons front rest ih =>
    simp only [List.cons_append] at simple ⊢
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp simple
    have notFirst : point ≠ start := by rintro rfl; simp at fresh
    have notSecond : point ≠ front := by
      rintro rfl
      have := (List.nodup_cons.mp tail).1
      simp at this
    rw [List.getLast?_cons,Option.getD_some]
    refine ⟨(ih tail).1,fun other => ?_⟩
    rw [cons,(ih tail).2]
    simp [notFirst,notSecond]

end PortAdj

theorem ports_of_piece {left right : V} {support : Set V}
    (mem : support ∈ pieces left right stop start chain) :
    ∃ first second, PortAdj (start :: (chain ++ [stop])) first second ∧
      support = {left,right,first,second} := by
  induction chain generalizing start with
  | nil =>
    refine ⟨stop,start,.inr List.infix_rfl,?_⟩
    exact mem
  | cons front rest ih =>
    rw [pieces,Set.mem_insert_iff] at mem
    rcases mem with eq|hit
    · exact ⟨start,front,PortAdj.cons.mpr (.inl ⟨rfl,rfl⟩),eq⟩
    obtain ⟨first,second,edge,eq⟩ := ih hit
    exact ⟨first,second,PortAdj.cons.mpr (.inr (.inr edge)),eq⟩

variable (shell : Collar D F I) {idx : I}

def portChain (idx : I) :=
  shell.r.d (shell.g idx) :: (shell.L idx ++ [shell.r.d (shell.f idx)])

theorem port_simple (idx : I) : (shell.portChain idx).Nodup := by
  have diff := shell.r.injective.ne (shell.r.distinct (shell.p idx) (shell.left idx) (shell.right idx))
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨shell.distinct idx,by simp,?_⟩⟩
  · simp [diff.symm,(shell.tip_neq idx (shell.g idx)).2.2]
  intro point mem other single
  rw [List.mem_singleton.mp single]
  exact shell.apart idx _ mem _

theorem port_mem : point ∈ shell.portChain idx ↔
    point = shell.r.d (shell.g idx) ∨ point = shell.r.d (shell.f idx) ∨ point ∈ shell.L idx := by
  simp only [portChain,List.mem_cons,List.mem_append]
  tauto

theorem port_new (mem : point ∈ shell.portChain idx) : ¬ Used D point := by
  rcases shell.port_mem.mp mem with rfl|rfl|priv
  · exact shell.r.fresh _
  · exact shell.r.fresh _
  exact shell.fresh idx _ priv

theorem port_private (edge : PortAdj (shell.portChain idx) first second) :
    first ∈ shell.L idx ∨ second ∈ shell.L idx := by
  have atStart {other} (hit : PortAdj (shell.portChain idx) (shell.r.d (shell.g idx)) other) :
      other ∈ shell.L idx := by
    have simple := shell.port_simple idx
    have nonempty := shell.positive idx
    unfold portChain at simple hit
    cases eq : shell.L idx with
    | nil => contradiction
    | cons front rest =>
      rw [eq,List.cons_append] at simple hit
      rw [PortAdj.head simple] at hit
      simp [hit]
  have diff := edge.ne (shell.port_simple idx)
  rcases shell.port_mem.mp edge.left with rfl|rfl|mem
  · exact .inr (atStart edge)
  · rcases shell.port_mem.mp edge.right with rfl|rfl|mem
    · exact .inl (atStart edge.symm)
    · exact (diff rfl).elim
    exact .inr mem
  exact .inl mem

theorem port_index (priv : point ∈ shell.L idx) {axis : I}
    (mem : point ∈ shell.portChain axis) : idx = axis := by
  rcases shell.port_mem.mp mem with eq|eq|hit
  · exact (shell.apart _ _ priv _ eq).elim
  · exact (shell.apart _ _ priv _ eq).elim
  exact shell.separate _ _ _ priv hit

theorem port_unique (edge : PortAdj (shell.portChain idx) first second) {axis : I}
    (also : PortAdj (shell.portChain axis) first second) : idx = axis := by
  rcases shell.port_private edge with priv|priv
  · exact shell.port_index priv also.left
  exact shell.port_index priv also.right

theorem port_around (priv : point ∈ shell.L idx) :
    ∃ prev next, prev ≠ next ∧ ∀ other, PortAdj (shell.portChain idx) point other ↔
      other = prev ∨ other = next := by
  obtain ⟨before,after,split⟩ := List.append_of_mem priv
  have simple := shell.port_simple idx
  unfold portChain at simple ⊢
  rw [split] at simple ⊢
  exact ⟨_,_,PortAdj.around before after simple⟩

theorem port_excludes_axis (fresh : ¬Used D point) (idx : I) :
    point ≠ shell.a idx ∧ point ≠ shell.b idx :=
  ⟨fun eq => fresh (eq.symm ▸ (shell.p idx).existing.1),
    fun eq => fresh (eq.symm ▸ (shell.p idx).existing.2.1)⟩

theorem port_at_private (done : shell.Done E) (priv : point ∈ shell.L idx)
    {cell : Tet V} (block : cell ∈ E.blocks) (hit : point ∈ Set.range cell) :
    ∃ other, PortAdj (shell.portChain idx) point other ∧
      Set.range cell = {shell.a idx,shell.b idx,point,other} := by
  obtain ⟨first,second,edge,eq⟩ := ports_of_piece (shell.private_only done priv block hit)
  obtain ⟨notLeft,notRight⟩ := shell.port_excludes_axis (shell.fresh idx _ priv) idx
  rw [eq] at hit
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,notLeft,notRight,false_or] at hit
  rcases hit with rfl|rfl
  · exact ⟨_,edge,eq⟩
  exact ⟨_,PortAdj.symm edge,by rw [eq,Set.pair_comm first]⟩

theorem private_port_block (done : shell.Done E) (priv : point ∈ shell.L idx)
    (edge : PortAdj (shell.portChain idx) point other) :
    ∃ cell ∈ E.blocks, Set.range cell = {shell.a idx,shell.b idx,point,other} ∧
      ∀ block ∈ E.blocks, contains block point other → block = cell := by
  have fresh := shell.fresh idx _ priv
  obtain ⟨notLeft,notRight⟩ := shell.port_excludes_axis fresh idx
  have existsCell : ∃ cell ∈ E.blocks,
      Set.range cell = {shell.a idx,shell.b idx,point,other} := by
    by_contra missing
    obtain ⟨prev,next,_,sides⟩ := shell.port_around priv
    obtain ⟨alt,only⟩ : ∃ alt, ∀ candidate, PortAdj (shell.portChain idx) point candidate →
        candidate ≠ other → candidate = alt := by
      rcases (sides other).mp edge with rfl|rfl
      · exact ⟨next,fun candidate hit ne => ((sides candidate).mp hit).resolve_left ne⟩
      exact ⟨prev,fun candidate hit ne => ((sides candidate).mp hit).resolve_right ne⟩
    have forced : ∀ cell ∈ E.blocks, point ∈ Set.range cell →
        Set.range cell = {shell.a idx,shell.b idx,point,alt} := by
      intro cell block hit
      obtain ⟨candidate,adj,eq⟩ := shell.port_at_private done priv block hit
      have ne : candidate ≠ other := by rintro rfl; exact missing ⟨_,block,eq⟩
      rw [eq,only candidate adj ne]
    obtain ⟨cell,block,hit⟩ := (done.used point).mpr (.inr (.inr ⟨idx,priv⟩))
    have eq := forced _ block hit
    have ends : contains cell (shell.a idx) (shell.b idx) := by simp [contains,eq]
    have inside := (done.filled idx).1
    exact inside.2.2 ⟨point,⟨inside.1,notLeft.symm,notRight.symm,cell,block,ends,hit⟩,
      cell,⟨block,ends,hit⟩,fun candidate hc => E.once _ hc.1 _ block
        ((forced _ hc.1 hc.2.2).trans eq.symm)⟩
  obtain ⟨cell,block,eq⟩ := existsCell
  refine ⟨cell,block,eq,?_⟩
  rintro candidate hc ⟨hp,ho⟩
  obtain ⟨neighbor,_,support⟩ := shell.port_at_private done priv hc hp
  obtain ⟨left,right⟩ := shell.port_excludes_axis (shell.port_new edge.right) idx
  have diff := (edge.ne (shell.port_simple idx)).symm
  rw [support] at ho
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,left,right,diff,false_or] at ho
  exact E.once _ hc _ block (by rw [support,eq,ho])

theorem port_block (done : shell.Done E) (edge : PortAdj (shell.portChain idx) first second) :
    ∃ cell ∈ E.blocks, Set.range cell = {shell.a idx,shell.b idx,first,second} ∧
      ∀ block ∈ E.blocks, contains block first second → block = cell := by
  rcases shell.port_private edge with priv|priv
  · exact shell.private_port_block done priv edge
  obtain ⟨cell,block,eq,unique⟩ := shell.private_port_block done priv edge.symm
  exact ⟨cell,block,by rw [eq,Set.pair_comm second],fun other ho hits => unique _ ho hits.symm⟩

variable {corner : V}

theorem port_endpoint (ends : corner = shell.a idx ∨ corner = shell.b idx) : Used D corner := by
  rcases ends with rfl|rfl
  · exact (shell.p idx).existing.1
  exact (shell.p idx).existing.2.1

theorem port_outer (done : shell.Done E) (ends : corner = shell.a idx ∨ corner = shell.b idx)
    (edge : PortAdj (shell.portChain idx) first second) : outer E corner first second := by
  obtain ⟨cell,block,eq,unique⟩ := shell.port_block done edge
  have old := shell.port_endpoint ends
  have hit : contains cell corner first ∧ second ∈ Set.range cell := by
    rcases ends with rfl|rfl <;> simp [contains,eq]
  exact ⟨⟨fun he => shell.port_new edge.left (he ▸ old),
    fun he => shell.port_new edge.right (he ▸ old),edge.ne (shell.port_simple idx),
    cell,block,hit⟩,cell,⟨block,hit⟩,fun other ho => unique _ ho.1 ⟨ho.2.1.2,ho.2.2⟩⟩

theorem outer_port (full : shell.Full) (done : shell.Done E) (old : Used D corner)
    (tri : outer E corner first second) :
    ∃ idx, (corner = shell.a idx ∨ corner = shell.b idx) ∧
      PortAdj (shell.portChain idx) first second := by
  have fresh : ¬Used D first := shell.no_old full done ⟨_,tri⟩ old
  have fresh' : ¬Used D second := shell.no_old full done
    (Winding.Relative.outer_edge tri tri.1.2.1 (by tauto) (by tauto)) old
  obtain ⟨_,_,diff,cell,block,⟨hc,hf⟩,hs⟩ := tri.1
  rcases done.blocks _ block with prev|⟨side,eq⟩|⟨idx,mem⟩
  · exact (fresh ⟨_,prev,hf⟩).elim
  · rw [eq,shell.r.mem_cap] at hf hs
    exact (diff ((hf.resolve_left (fun hit => fresh (shell.r.used hit))).trans
      (hs.resolve_left (fun hit => fresh' (shell.r.used hit))).symm)).elim
  refine ⟨idx,shell.old_in_cell mem old hc,?_⟩
  obtain ⟨prev,next,edge,eq⟩ := ports_of_piece mem
  obtain ⟨left,right⟩ := shell.port_excludes_axis fresh idx
  obtain ⟨left',right'⟩ := shell.port_excludes_axis fresh' idx
  rw [eq] at hf hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,left,right,left',right',false_or] at hf hs
  rcases hf with rfl|rfl <;> rcases hs with rfl|rfl
  · contradiction
  · exact edge
  · exact PortAdj.symm edge
  contradiction

theorem outer_port_iff (full : shell.Full) (done : shell.Done E) (old : Used D corner) :
    outer E corner first second ↔ ∃! idx, (corner = shell.a idx ∨ corner = shell.b idx) ∧
      PortAdj (shell.portChain idx) first second := by
  constructor
  · intro tri
    obtain ⟨idx,ends,edge⟩ := shell.outer_port full done old tri
    exact ⟨idx,⟨ends,edge⟩,fun _ hit => shell.port_unique hit.2 edge⟩
  rintro ⟨idx,⟨ends,edge⟩,_⟩
  exact shell.port_outer done ends edge

end CFMP7.Combinatorics.Collar
