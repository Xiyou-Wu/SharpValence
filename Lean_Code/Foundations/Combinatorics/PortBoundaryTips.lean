import Lean_Code.Foundations.Combinatorics.PortBoundarySides

noncomputable section
namespace CFMP7.Combinatorics.Collar
open Ball AxisPath Winding.Relative
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {idx : I} {side : F}
variable {corner first second point other : V}
variable (shell : Collar D F I)

theorem port_face_cover (full : shell.Full) (tri : outer D corner first second) :
    ∃! side, shell.r.base side = {corner,first,second} := by
  obtain ⟨axis,ends⟩ := full _ _ ⟨_,tri⟩
  have aligned : outer D (shell.a axis) (shell.b axis) second ∧
      ({shell.a axis,shell.b axis,second} : Set V) = {corner,first,second} := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨tri,rfl⟩
    exact ⟨Roof.outer_reorder tri (Set.insert_comm ..) tri.1.1.symm tri.1.2.2.1 tri.1.2.1,
      Set.insert_comm ..⟩
  have existsSide : ∃ side, shell.r.base side = {corner,first,second} := by
    rw [← aligned.2]
    rcases (shell.p axis).ends aligned.1 with rfl|rfl
    · exact ⟨_,shell.left axis⟩
    exact ⟨_,shell.right axis⟩
  obtain ⟨side,eq⟩ := existsSide
  exact ⟨_,eq,fun _ hit => shell.r.once _ _ (hit.trans eq.symm).subset⟩

theorem port_g_iff : PortAdj (shell.portChain idx) (shell.r.d (shell.g idx)) point ↔
    (shell.L idx).head? = some point := by
  have simple := shell.port_simple idx
  obtain ⟨front,rest,eq⟩ := List.exists_cons_of_ne_nil (shell.positive idx)
  rw [portChain,eq,List.cons_append] at simple ⊢
  rw [PortAdj.head simple]
  simp [eq_comm]

theorem port_f_iff : PortAdj (shell.portChain idx) (shell.r.d (shell.f idx)) point ↔
    (shell.L idx).getLast? = some point := by
  have simple : (shell.portChain idx).reverse.Nodup := by simpa using shell.port_simple idx
  obtain ⟨front,rest,eq⟩ := List.exists_cons_of_ne_nil
    (show (shell.L idx).reverse ≠ [] by simpa using shell.positive idx)
  rw [← PortAdj.reverse_iff,← List.head?_reverse]
  rw [shell.port_reverse,eq,List.cons_append] at simple ⊢
  rw [PortAdj.head simple]
  simp [eq_comm]

theorem port_tip_iff : PortAdj (shell.portChain idx) (shell.r.d side) point ↔
    (side = shell.g idx ∧ (shell.L idx).head? = some point) ∨
      (side = shell.f idx ∧ (shell.L idx).getLast? = some point) := by
  constructor
  · intro edge
    rcases shell.port_mem.mp edge.left with eq|eq|priv
    · have := shell.r.injective eq
      subst side
      exact .inl ⟨rfl,shell.port_g_iff.mp edge⟩
    · have := shell.r.injective eq
      subst side
      exact .inr ⟨rfl,shell.port_f_iff.mp edge⟩
    exact (shell.apart idx _ priv _ rfl).elim
  rintro (⟨rfl,hit⟩|⟨rfl,hit⟩)
  · exact shell.port_g_iff.mpr hit
  exact shell.port_f_iff.mpr hit

theorem port_by_side (left : shell.a idx ∈ shell.r.base side)
    (right : shell.b idx ∈ shell.r.base side) :
    ∃! point, PortAdj (shell.portChain idx) (shell.r.d side) point := by
  obtain ⟨third,tri,eq⟩ := shell.r.other (shell.p idx).left.1.1 left right
  rcases (shell.p idx).ends tri with rfl|rfl
  · have same : side = shell.f idx := shell.r.once _ _ (eq.trans (shell.left idx).symm).subset
    subst side
    have hit := List.getLast?_eq_some_getLast (shell.positive idx)
    exact ⟨_,shell.port_f_iff.mpr hit,fun _ edge =>
      Option.some.inj ((shell.port_f_iff.mp edge).symm.trans hit)⟩
  have same : side = shell.g idx := shell.r.once _ _ (eq.trans (shell.right idx).symm).subset
  subst side
  have hit := List.head?_eq_some_head (shell.positive idx)
  exact ⟨_,shell.port_g_iff.mpr hit,fun _ edge =>
    Option.some.inj ((shell.port_g_iff.mp edge).symm.trans hit)⟩

theorem port_tip_private (edge : PortAdj (shell.portChain idx) (shell.r.d side) point) :
    point ∈ shell.L idx := (shell.port_private edge).resolve_left (shell.tip_neq idx side).2.2

theorem port_at_corner (full : shell.Full) (mem : corner ∈ shell.r.base side)
    (hit : other ∈ shell.r.base side) (ne : corner ≠ other) :
    ∃ axis point, shell.PairAt corner other axis ∧ point ∈ shell.L axis ∧
      PortAdj (shell.portChain axis) (shell.r.d side) point := by
  obtain ⟨axis,ends⟩ := full corner other (outer_edge (shell.r.face side) ne mem hit)
  obtain ⟨left,right⟩ : shell.a axis ∈ shell.r.base side ∧ shell.b axis ∈ shell.r.base side := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem,hit⟩
    exact ⟨hit,mem⟩
  obtain ⟨point,edge,_⟩ := shell.port_by_side left right
  exact ⟨axis,point,ends,shell.port_tip_private edge,edge⟩

theorem port_two_faces (done : shell.Done E) (left : outer E corner point first)
    (right : outer E corner point second) (diff : first ≠ second) :
    ∀ other, outer E corner point other ↔ other = first ∨ other = second := by
  obtain ⟨_,_,_,⟨path⟩⟩ := done.long.shell.path corner point ⟨_,left⟩
  have one := path.ends left
  have two := path.ends right
  intro other
  constructor
  · intro tri
    have := path.ends tri
    grind
  rintro (rfl|rfl) <;> assumption

theorem tip_port_pair (full : shell.Full) (done : shell.Done E)
    (base : shell.r.base side = {corner,first,second}) (tri : outer D corner first second) :
    ∃ axis axis' prev next, shell.PairAt corner first axis ∧ shell.PairAt corner second axis' ∧
      axis ≠ axis' ∧ prev ∈ shell.L axis ∧ next ∈ shell.L axis' ∧ prev ≠ next ∧
      PortAdj (shell.portChain axis) (shell.r.d side) prev ∧
      PortAdj (shell.portChain axis') (shell.r.d side) next ∧
      ∀ other, outer E corner (shell.r.d side) other ↔ other = prev ∨ other = next := by
  have mem : corner ∈ shell.r.base side := by simp [base]
  obtain ⟨axis,prev,one,priv,edge⟩ := shell.port_at_corner full mem (by simp [base]) tri.1.1
  obtain ⟨axis',next,two,priv',edge'⟩ := shell.port_at_corner full mem (by simp [base]) tri.1.2.1
  have different : axis ≠ axis' := by
    rintro rfl
    have diff := tri.1.2.2.1
    unfold PairAt at one two
    grind
  have diff : prev ≠ next := by
    rintro rfl
    exact different (shell.separate _ _ _ priv priv')
  have endpoint {axis value} (pair : shell.PairAt corner value axis) :
      corner = shell.a axis ∨ corner = shell.b axis := pair.imp And.left And.left
  exact ⟨axis,axis',prev,next,one,two,different,priv,priv',diff,edge,edge',
    shell.port_two_faces done (shell.port_outer done (endpoint one) edge)
      (shell.port_outer done (endpoint two) edge') diff⟩

theorem tip_port_sides (full : shell.Full) (done : shell.Done E) (mem : corner ∈ shell.r.base side) :
    ∃ first second, shell.r.base side = {corner,first,second} ∧ outer D corner first second ∧
      ∃ axis axis' prev next, shell.PairAt corner first axis ∧ shell.PairAt corner second axis' ∧
        axis ≠ axis' ∧ prev ∈ shell.L axis ∧ next ∈ shell.L axis' ∧ prev ≠ next ∧
        PortAdj (shell.portChain axis) (shell.r.d side) prev ∧
        PortAdj (shell.portChain axis') (shell.r.d side) next ∧
        ∀ other, outer E corner (shell.r.d side) other ↔ other = prev ∨ other = next := by
  obtain ⟨first,hit,diff⟩ : ∃ first ∈ shell.r.base side, corner ≠ first := by
    obtain ⟨ne,_,_,_⟩ := (shell.r.face side).1
    by_cases eq : corner = shell.r.a side
    · exact ⟨shell.r.b side,by simp [Roof.base],eq.symm ▸ ne⟩
    exact ⟨shell.r.a side,by simp [Roof.base],eq⟩
  obtain ⟨second,tri,base⟩ := shell.r.other diff mem hit
  exact ⟨_,_,base,tri,shell.tip_port_pair full done base tri⟩

theorem PortAdj.long_head {chain : List V} {start stop : V} (enough : 2 ≤ chain.length)
    (simple : (start :: (chain ++ [stop])).Nodup) :
    ∃ front next, chain.head? = some front ∧ front ∈ chain ∧ next ∈ chain ∧
      ∀ other, PortAdj (start :: (chain ++ [stop])) front other ↔ other = start ∨ other = next := by
  match chain with
  | [] => simp at enough
  | [_] => simp at enough
  | front :: next :: rest =>
    have sides := PortAdj.around (point := front) [] (next :: rest) simple
    exact ⟨front,next,rfl,by simp,by simp,sides.2⟩

theorem port_extremes (full : shell.Full) (done : shell.Done E) (enough : 2 ≤ (shell.L idx).length) :
    ∃ front back next prev, (shell.L idx).head? = some front ∧ (shell.L idx).getLast? = some back ∧
      front ∈ shell.L idx ∧ back ∈ shell.L idx ∧ front ≠ back ∧
      next ∈ shell.L idx ∧ prev ∈ shell.L idx ∧ front ≠ next ∧ back ≠ prev ∧
      ∀ corner, (corner = shell.a idx ∨ corner = shell.b idx) → ∀ other,
        (outer E corner front other ↔ other = shell.r.d (shell.g idx) ∨ other = next) ∧
        (outer E corner back other ↔ other = shell.r.d (shell.f idx) ∨ other = prev) := by
  have simple := shell.port_simple idx
  have reversed : (shell.portChain idx).reverse.Nodup := by simpa using simple
  rw [shell.port_reverse] at reversed
  obtain ⟨front,next,head,frontMem,nextMem,one⟩ := PortAdj.long_head enough simple
  obtain ⟨back,prev,last,backMem,prevMem,two⟩ := PortAdj.long_head
    (by simpa using enough : 2 ≤ (shell.L idx).reverse.length) reversed
  rw [List.head?_reverse] at last
  rw [List.mem_reverse] at backMem prevMem
  simp only [← shell.port_reverse,PortAdj.reverse_iff] at two
  have distinct : front ≠ back := by
    rintro rfl
    have shared := (one _).mp (PortAdj.symm (shell.port_f_iff.mpr last))
    have diff := shell.r.injective.ne (shell.r.distinct (shell.p idx) (shell.left idx) (shell.right idx))
    exact shared.elim diff (shell.apart _ _ nextMem _).symm
  refine ⟨front,back,next,prev,head,last,frontMem,backMem,distinct,nextMem,prevMem,
    ((one next).mpr (.inr rfl)).ne simple,((two prev).mpr (.inr rfl)).ne simple,?_⟩
  intro corner ends other
  exact ⟨(shell.private_port_iff full done frontMem ends).trans (one _),
    (shell.private_port_iff full done backMem ends).trans (two _)⟩

end CFMP7.Combinatorics.Collar
