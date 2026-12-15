import Lean_Code.Foundations.Assembly.Exhaust
import Lean_Code.Foundations.Assembly.Rigid
import Lean_Code.Foundations.Combinatorics.LiftData
import Lean_Code.Foundations.Annulus.Handoff
import Lean_Code.Foundations.Winding.SphereEdges
import Lean_Code.Foundations.Flow.Handoff

noncomputable section
namespace CFMP7.Assembly
open Spec Combinatorics Descent.Rigidity
open scoped Classical

def Radial : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Ball.Complex V), Ball.Qualified D →
    ∀ p, Ball.Representative D p → ∀ x y, Ball.inner D x y → Ball.Single D p x y

def FramesExist : Prop :=
  ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Ball.Qualified D →
    ∀ p, Ball.Representative D p → ∀ t ∈ D.blocks, ∃ R, Ball.Concentric D t p R

def Movies : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Ball.Complex V), Ball.Qualified D →
    ∀ p, Ball.Representative D p → ∀ t ∈ D.blocks, ∀ R, Ball.Concentric D t p R →
      Ball.A p t ≤ 0 → Nonempty (Winding.BallMovie D t p R)

def DiskCharts : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Ball.Complex V), Ball.Qualified D →
    ∀ p, Ball.Representative D p → ∀ t ∈ D.blocks, ∀ R, Ball.Concentric D t p R →
      ∀ a : Ball.Pair, Ball.Inside D t a.1 →
        ∃ C : Annulus.Chart D (Ball.axes t a) (Ball.transformed p R a),
          Real.cosh C.H = Ball.X p (Ball.axes t a 0) (Ball.axes t a 1)

theorem sources (rad : Radial) (layers : Flow.AvailableLayers) (frames : FramesExist)
    (movie : Movies) (dc : DiskCharts) : Ball.SourceTheorem := by
  intro V _ _ D hq p hp
  refine ⟨rad V D hq p hp,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := frames V D hq p hp t ht
  refine ⟨R,hR,movie V D hq p hp t ht R hR,?_,?_⟩
  · intro a ha
    obtain ⟨f,b,c,J,hs,hi,hstep⟩ := layers V D hq t ht a ha
    exact Flow.run_of_layers hs hi hstep
  · intro a ha
    obtain ⟨C,hx⟩ := dc V D hq p hp t ht R hR a ha
    exact C.contactData ht hx

variable {T : Type} [Fintype T] {P : Realization.Pairing T}

structure Tower (P : Realization.Pairing T) where
  Q : Flags.Pairing T
  r : Relabel P (Glue.pairing Q)
  U : Type
  Γ : Type
  count : Countable U
  R : Flags.Pairing U
  m : Marking R Q
  unbranched : m.Unbranched
  act : Γ → Marking R R
  surj : Function.Surjective m.label
  fixed : ∀ g u, m.label ((act g).label u) = m.label u
  trans : ∀ u v, m.label u = m.label v → ∃ g, (act g).label u = v

def Tower.up (k : Tower P) : Lifts P k.U (Flags.Edge k.R) k.Γ :=
  k.m.lifts k.r k.act k.surj k.fixed k.trans

def Tower.GeometricEnds (k : Tower P) : Prop :=
  ∀ l, k.up.LimitData l → Endpoints k.up l

def Towers : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Orientable P → Seven P →
    ∃ (k : Tower P) (s : k.up.Exhaustion), k.up.Sectors s ∧ k.GeometricEnds

def Gluing : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Orientable P → Seven P → ∀ d : Spec.Edge P → ℝ, (∀ e, 0 < d e ∧ d e ≤ 4) →
    ∀ h : Closed P (Limits.X d), CoverData (Realization.gramOf_compatible
      (edgeMap P) (Limits.X d) h.pos)

theorem from_tower (pack : Ball.Packing) (src : Ball.SourceTheorem) (rig : BKM)
    (h7 : Seven P) (k : Tower P) (s : k.up.Exhaustion) (sec : k.up.Sectors s)
    (ends : k.GeometricEnds) :
    ∃ d : Edge P → ℝ, (∀ e, 0 < d e ∧ d e ≤ 4) ∧ Closed P (Limits.X d) := by
  letI := k.count
  letI := Marking.countable_edges k.R
  obtain ⟨L,hL⟩ := k.up.stages_of_exhaustion s pack src sec
  obtain ⟨l,hl,_⟩ := k.up.limit_data h7 hL
  obtain ⟨d,_,hd,hc⟩ := k.up.common_of_invariant hl (invariant rig (ends l hl))
  exact ⟨d,hd,hc⟩

end CFMP7.Assembly

namespace CFMP7
open Assembly Descent.Rigidity

theorem marked_full_of_inputs (pack : Ball.Packing) (src : Ball.SourceTheorem)
    (towers : Towers) (rig : BKM) (glue : Gluing) : Spec.Full := by
  intro T _ _ P o h7
  obtain ⟨k,s,hs,he⟩ := towers T P o h7
  obtain ⟨d,hd,hc⟩ := from_tower pack src rig h7 k s hs he
  exact realized_of_development hc (develops rig (glue T P o h7 d hd hc))

theorem reduction (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (frames : FramesExist) (movie : Movies)
    (dc : DiskCharts) (rad : Radial) (towers : Towers) (rig : BKM) (glue : Gluing) :
    Spec.Full ∧ Spec.Partial := by
  have full := marked_full_of_inputs (Winding.packing_of_euclidean pack)
    (sources rad layers frames movie dc) towers rig glue
  exact ⟨full, Spec.partial_of_full full⟩

end CFMP7
