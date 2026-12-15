import Lean_Code.Foundations.Assembly.BoundaryRoute
import Lean_Code.Foundations.Descent.ModelPatch
import Lean_Code.Foundations.Descent.PairDescent
import Lean_Code.Foundations.Flow.ThreeControl
import Lean_Code.Foundations.Winding.SphereOrder
import Lean_Code.Foundations.Winding.CutFan
import Lean_Code.Foundations.Winding.CutRow

noncomputable section
namespace CFMP7.Assembly
open scoped Classical
open Ball Annulus Winding Spec Combinatorics

section
variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

theorem control_of_cut (q : Qualified D) (hp : Representative D p)
    (single : Flow.SingleResidual D) (paths : Relative.StarPaths D)
    (fill : Relative.Exact D) (euler : ∀ u, Cut.DiskEuler D u)
    (hs : Cut.LocalShort D p) : Controlled D p := by
  have lengths (x y : V) (hi : inner D x y) :
      ∃ H, 0 ≤ H ∧ Real.cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
    let v : Tet V := ![x,y,x,y]
    obtain ⟨_,C,hx⟩ := single_chart hp v hi
    by_cases h : Flow.Three D x y
    · exact Flow.Three.length (v := v) h hp C hx
    exact upper_of_single (single_of_routes hp hi (single x y hi h))
  refine ⟨hp,?_,lengths⟩
  intro t ht
  obtain ⟨h,⟨f⟩⟩ := Cut.flag_exists hp (t 0)
  obtain ⟨R,hR,hr,hp'⟩ := hs t ht
  refine ⟨f.positive_of_transport q hp (euler _) (f.inner_row q paths fill hp hs) ht ⟨0,rfl⟩,
    bound_of_short hp ht hR ?_ (short_axis hr hp')⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

theorem short_of_runs (q : Qualified D) (hp : Representative D p)
    (run : ∀ t ∈ D.blocks, ∀ a : Ball.Pair, Inside D t a.1 → Run D (axes t a)) :
    Cut.LocalShort D p := by
  intro t ht
  obtain ⟨R,hR⟩ := frames_exist V D q p hp t ht
  refine ⟨R,hR,routing_of_run (run t ht),projection_of_contacts ht ?_⟩
  intro a hi
  obtain ⟨C,hx⟩ := diskCharts V D q p hp t ht R hR a hi
  exact C.contactData ht hx

end

def PatchGluing : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Orientable P → Seven P → ∀ d : Spec.Edge P → ℝ, (∀ e, 0 < d e ∧ d e ≤ 4) →
    ∀ h : Closed P (Limits.X d),
    let c := Realization.gramOf_compatible (Spec.edgeMap P) (Limits.X d) h.pos
    ∃ (I : Type) (p : I → Descent.Patch (Realization.Glued c)),
      Descent.Patch.Agree p ∧ (∀ x, ∃ i, (p i).center = x) ∧
      (∀ i, (p i).Models (boundary c)) ∧ Descent.Patch.Piecewise c p

theorem realized_of_control {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
    (o : Orientable P) (h7 : Seven P) (k : Tower P) (s : k.up.Exhaustion)
    (hc : k.up.HasControl s) (hs : k.up.Sectors s)
    (en : ∀ l, k.up.LimitData l → k.up.PairDevelopment l)
    (rig : Descent.Rigidity.CrossRigidity) (glue : PatchGluing) : Realized P := by
  letI := k.count
  letI := Marking.countable_edges k.R
  obtain ⟨l,hl⟩ := k.up.limit_of_control h7 s hc hs
  obtain ⟨d,_,hd,h⟩ := Lifts.closed_of_pairs rig h7 hl (en l hl)
  obtain ⟨I,p,ha,hc,hm,hp⟩ := glue T P o h7 d hd h
  exact ⟨_,h,marked_pieces _,Descent.Patch.atlas _ p ha hc hm hp⟩

end CFMP7.Assembly

namespace CFMP7
open Assembly Spec Combinatorics Ball Winding
open scoped Classical

def Assembly.FiniteInputs (s : Level) : Prop :=
  letI := s.finite
  Nonempty (Radii.SphereOrder s.ball) ∧ Flow.SingleResidual s.ball ∧
  Relative.StarPaths s.ball ∧ Relative.Exact s.ball ∧
  (∀ u, Cut.DiskEuler s.ball u) ∧
  ∀ t ∈ s.ball.blocks, ∀ a : Ball.Pair, Inside s.ball t a.1 → Run s.ball (axes t a)

theorem Assembly.FiniteInputs.control {s : Level} (h : FiniteInputs s) :
    ∃ p : s.Rep, Controlled s.ball p.val := by
  letI := s.finite
  obtain ⟨⟨b⟩,one,paths,fill,euler,run⟩ := h
  obtain ⟨p,hp⟩ := b.mesh s.ok
  have hr := hp.representative
  exact ⟨⟨_,hr⟩,control_of_cut s.ok hr one paths fill euler (short_of_runs s.ok hr run)⟩

theorem marked_pair_of_local
    (windows : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∃ g : Growing r, ∀ n i, FiniteInputs (g.w n i).l)
    (ends : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
      Seven P → ∀ (Q : Flags.Pairing T) (r : Relabel P (Glue.pairing Q)),
      ∀ l, (canonical Q r).up.LimitData l → (canonical Q r).up.PairDevelopment l)

    (rig : Descent.Rigidity.CrossRigidity) (glue : PatchGluing) :
    Spec.Full ∧ Spec.Partial := by
  suffices hh : Spec.Full from ⟨hh,partial_of_full hh⟩
  intro T _ _ P o h7
  obtain ⟨Q,σ,h⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,h⟩
  obtain ⟨g,hg⟩ := windows T P h7 Q r
  exact realized_of_control ⟨Q,σ,h⟩ h7 (canonical Q r) g.exhaustion
    (fun n i => (hg n i).control) g.sectors_full (ends T P h7 Q r) rig glue

end CFMP7
