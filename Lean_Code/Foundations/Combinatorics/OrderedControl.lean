import Lean_Code.Foundations.Combinatorics.StepOrder
import Lean_Code.Foundations.Combinatorics.RingOrder
import Lean_Code.Foundations.Winding.SphereEdges

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Finset
open scoped Classical

namespace EvenOrder
variable {V : Type} {D : Ball.Complex V} {p : V → V3} (ord : EvenOrder V)

theorem rim_iff {x y : V} : rim (ord.copy D) x y ↔ rim D x y := by
  simp only [rim,ord.outer_iff]

theorem det (p : V → V3) (cell : Tet V) : A p (ord.block cell) = A p cell :=
  Combinatorics.EvenOrder.det ⟨ord.perm cell,ord.even cell,rfl⟩ p

theorem representative (hp : Representative D p) : Representative (ord.copy D) p := by
  refine ⟨hp.1,?_,?_⟩
  · intro x y ne
    simpa only [ord.rim_iff] using hp.2.1 x y ne
  · intro dst hd x y z ho hf
    obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
    exact hp.2.2 src hs x y z (ord.orientation ho) (ord.outer_iff.mp hf)

theorem controlled (hp : Ball.Controlled D p) : Ball.Controlled (ord.copy D) p := by
  refine ⟨ord.representative hp.1,?_,fun x y hi => hp.2.2 x y (ord.inner_iff.mp hi)⟩
  intro dst hd
  obtain ⟨src,hs,rfl⟩ := mem_image.mp hd
  rw [ord.det]
  exact hp.2.1 src hs

theorem mesh (hp : Winding.Mesh D p) : Winding.Mesh (ord.copy D) p := by
  refine ⟨hp.exterior,(ord.representative hp.representative).2.2,?_,?_,?_⟩
  · simpa only [Winding.EdgeCones,ord.rim_iff] using hp.cone
  · exact fun x y hr => hp.tangent x y (ord.rim_iff.mp hr)
  · exact fun x y u v point hr hs => hp.distinct x y u v point (ord.rim_iff.mp hr) (ord.rim_iff.mp hs)

theorem level_control {level : Assembly.Level} {raw : Ball.Complex level.V}
    (order : EvenOrder level.V) (eq : level.ball = order.copy raw)
    (hc : ∃ p, Ball.Controlled raw p) :
    ∃ p : level.Rep, Ball.Controlled level.ball p.val := by
  obtain ⟨p,hp⟩ := hc
  have copied : Ball.Controlled level.ball p := eq.symm ▸ order.controlled hp
  exact ⟨⟨p,copied.1⟩,copied⟩

end EvenOrder

theorem Stage.level_control {T : Type} [Fintype T] {Q : Flags.Pairing T}
    {P : Realization.Pairing T} (src : Stage Q) (rel : Relabel P (Glue.pairing Q))
    (hc : ∃ p, Ball.Controlled src.ball p) :
    ∃ p : (src.level rel).Rep, Ball.Controlled (src.level rel).ball p.val :=
  (src.layout rel).level_control (level := src.level rel) rfl hc

end CFMP7.Combinatorics.StepTower
