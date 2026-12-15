import Lean_Code.Foundations.Combinatorics.PortBoundary

noncomputable section
namespace CFMP7.Combinatorics.Collar
open Ball AxisPath Winding.Relative
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {idx : I}
variable {corner first second point other : V}
variable (shell : Collar D F I)

theorem port_reverse (idx : I) : (shell.portChain idx).reverse =
    shell.r.d (shell.f idx) :: ((shell.L idx).reverse ++ [shell.r.d (shell.g idx)]) := by
  simp [portChain]

theorem outer_port_from_f (full : shell.Full) (done : shell.Done E) (old : Used D corner) :
    outer E corner first second ↔ ∃! idx, (corner = shell.a idx ∨ corner = shell.b idx) ∧
      PortAdj (shell.r.d (shell.f idx) :: ((shell.L idx).reverse ++ [shell.r.d (shell.g idx)]))
        first second := by
  simp only [← shell.port_reverse,PortAdj.reverse_iff]
  exact shell.outer_port_iff full done old

theorem outer_has_old (done : shell.Done E) (tri : outer E corner first second) :
    Used D corner ∨ Used D first ∨ Used D second := by
  by_contra! fresh
  obtain ⟨one,two,three,cell,block,⟨hc,hf⟩,hs⟩ := tri.1
  rcases done.blocks _ block with old|⟨side,eq⟩|⟨axis,mem⟩
  · exact fresh.1 ⟨_,old,hc⟩
  · rw [eq,shell.r.mem_cap] at hc hf
    exact one ((hc.resolve_left (fun hit => fresh.1 (shell.r.used hit))).trans
      (hf.resolve_left (fun hit => fresh.2.1 (shell.r.used hit))).symm)
  obtain ⟨prev,next,_,eq⟩ := ports_of_piece mem
  have locate (value : V) (new : ¬Used D value) (hit : value ∈ Set.range cell) :
      value = prev ∨ value = next := by
    obtain ⟨left,right⟩ := shell.port_excludes_axis new axis
    simpa [eq,left,right] using hit
  have := locate _ fresh.1 hc
  have := locate _ fresh.2.1 hf
  have := locate _ fresh.2.2 hs
  grind

theorem outer_ports (full : shell.Full) (done : shell.Done E) (tri : outer E corner first second) :
    ∃ axis old priv neighbor, ({corner,first,second} : Set V) = {old,priv,neighbor} ∧
      (old = shell.a axis ∨ old = shell.b axis) ∧ priv ∈ shell.L axis ∧
      PortAdj (shell.portChain axis) priv neighbor ∧ Used D old ∧
      ¬Used D priv ∧ ¬Used D neighbor := by
  obtain ⟨old,left,right,used,eq,face⟩ : ∃ old left right, Used D old ∧
      ({corner,first,second} : Set V) = {old,left,right} ∧ outer E old left right := by
    obtain ⟨one,two,three,_⟩ := tri.1
    rcases shell.outer_has_old done tri with old|old|old
    · exact ⟨_,_,_,old,rfl,tri⟩
    · have eq : ({corner,first,second} : Set V) = {first,corner,second} := Set.insert_comm ..
      exact ⟨_,_,_,old,eq,Roof.outer_reorder tri eq one.symm three two⟩
    have eq : ({corner,first,second} : Set V) = {second,corner,first} := by
      ext value; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    exact ⟨_,_,_,old,eq,Roof.outer_reorder tri eq two.symm three.symm one⟩
  obtain ⟨axis,ends,edge⟩ := shell.outer_port full done used face
  rcases shell.port_private edge with priv|priv
  · exact ⟨_,_,_,_,eq,ends,priv,edge,used,shell.port_new edge.left,shell.port_new edge.right⟩
  exact ⟨_,_,_,_,by rw [eq,Set.pair_comm left],ends,priv,edge.symm,used,
    shell.port_new edge.right,shell.port_new edge.left⟩

theorem outer_not_three (full : shell.Full) (done : shell.Done E) (tri : outer E corner first second)
    {live : V → V → Prop} (spokes : ∀ left right, live left right → Used D left ∨ Used D right) :
    ¬live corner first ∨ ¬live first second ∨ ¬live second corner := by
  by_contra! all
  have noPair : ¬(Used D corner ∧ Used D first) := fun hit => shell.no_old full done ⟨_,tri⟩ hit.1 hit.2
  have noPair' : ¬(Used D first ∧ Used D second) := fun hit => shell.no_old full done
    (outer_edge tri tri.1.2.2.1 (by tauto) (by tauto)) hit.1 hit.2
  have noPair'' : ¬(Used D second ∧ Used D corner) := fun hit => shell.no_old full done
    (outer_edge tri tri.1.2.1.symm (by tauto) (by tauto)) hit.1 hit.2
  have one := spokes _ _ all.1
  have two := spokes _ _ all.2.1
  have three := spokes _ _ all.2.2
  tauto

theorem private_port_iff (full : shell.Full) (done : shell.Done E) (priv : point ∈ shell.L idx)
    (ends : corner = shell.a idx ∨ corner = shell.b idx) :
    outer E corner point other ↔ PortAdj (shell.portChain idx) point other := by
  refine ⟨fun tri => ?_,shell.port_outer done ends⟩
  obtain ⟨axis,_,edge⟩ := shell.outer_port full done (shell.port_endpoint ends) tri
  rwa [shell.port_index priv edge.left]

theorem private_port_sides (full : shell.Full) (done : shell.Done E)
    {before after : List V} (split : shell.L idx = before ++ point :: after) :
    let prev := before.getLast?.getD (shell.r.d (shell.g idx))
    let next := after.head?.getD (shell.r.d (shell.f idx))
    prev ≠ next ∧ ∀ corner, (corner = shell.a idx ∨ corner = shell.b idx) →
      ∀ other, outer E corner point other ↔ other = prev ∨ other = next := by
  have priv : point ∈ shell.L idx := List.mem_iff_append.mpr ⟨_,_,split⟩
  have simple := shell.port_simple idx
  rw [portChain,split] at simple
  obtain ⟨ne,sides⟩ := PortAdj.around before after simple
  refine ⟨ne,fun corner ends other => ?_⟩
  rw [shell.private_port_iff full done priv ends,portChain,split]
  exact sides _

theorem private_common_sides (full : shell.Full) (done : shell.Done E) (priv : point ∈ shell.L idx) :
    ∃ prev next, prev ≠ next ∧ PortAdj (shell.portChain idx) point prev ∧
      PortAdj (shell.portChain idx) point next ∧
      ∀ corner, (corner = shell.a idx ∨ corner = shell.b idx) →
        ∀ other, outer E corner point other ↔ other = prev ∨ other = next := by
  obtain ⟨prev,next,diff,sides⟩ := shell.port_around priv
  exact ⟨prev,next,diff,(sides _).mpr (.inl rfl),(sides _).mpr (.inr rfl),
    fun _ ends _ => (shell.private_port_iff full done priv ends).trans (sides _)⟩

theorem not_f_first (full : shell.Full) (done : shell.Done E)
    (ends : corner = shell.a idx ∨ corner = shell.b idx) {rest : List V}
    (split : shell.L idx = first :: second :: rest) :
    PortAdj (shell.r.d (shell.f idx) :: (shell.L idx ++ [shell.r.d (shell.g idx)]))
      first (shell.r.d (shell.f idx)) ∧ ¬outer E corner first (shell.r.d (shell.f idx)) := by
  have sides := shell.private_port_sides full done (before := []) (point := first)
    (after := second :: rest) split
  have diff := shell.r.injective.ne (shell.r.distinct (shell.p idx) (shell.left idx) (shell.right idx))
  have apart := shell.apart idx second (by simp [split]) (shell.f idx)
  constructor
  · rw [split,List.cons_append]
    exact PortAdj.cons.mpr (.inr (.inl ⟨rfl,rfl⟩))
  rw [sides.2 _ ends]
  exact not_or.mpr ⟨diff,apart.symm⟩

end CFMP7.Combinatorics.Collar
