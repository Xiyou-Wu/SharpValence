import Lean_Code.Interfaces.TargetChamber
import Lean_Code.Interfaces.AnnulusWitness
import Lean_Code.Proofs.Sharp.Lifted
import Lean_Code.Proofs.Family.ObserverLayer

/-! R2 §§4, 6, 7. A directed branch in a target wall region.
Positive order uses the time-first Lorentz coordinates and the induced
boundary orientation. No angle, hyperbolic shape, or sign assumption
is made about the original topological markings. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Filter Topology Set
open CFMPA.Kojima CFMPA.Quant.Axis CFMPA.Sharp
variable {W J : Type} {n : W → V4} {t : J → Tile n} {j : J} {a : Equiv.Perm Idx} {δ : ℝ}

/-- Midpoint and arbitrary interior observers calculate the same real
turn for the ordered branch. All choices of the connecting arcs and
of the detours in each outer window enter the last quantifier. -/
def PositiveTurn (t : J → Tile n) (j : J) (a : Equiv.Perm Idx) (δ : ℝ) : Prop :=
  let v := (t j).label ∘ a
  ∃ g : Tiled t (v 0) (v 1),
    0 < δ ∧ δ < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi ∧
    δ = Frame.Edge.width (t j).A a ∧ cornerTurn (t j) a δ ∧
    ProjectedTurn t j a δ ∧ Nonempty (Poles n (v 0) (v 1)) ∧
    ∀ p : Poles n (v 0) (v 1),
      δ = (p.z (v 3) / p.z (v 2)).arg ∧
      (∀ γ : Path (p.z (v 2)) (p.z (v 3)), p.Walk t (v 2) (v 3) γ → variation γ = δ) ∧
      ∀ o : H, p.Inside o → ∀ D : ℕ → Set J, (∀ k, ∀ᶠ l in atTop, k ∈ D l) →
        ∀ᶠ l in atTop,
          let O := p.outer t g.hn (D l)
          (Poles.OuterTree t (v 0) (v 1) (D l) (v 2) (v 3) →
            ∃ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ) ∧
          ∀ γ : Path (p.z (v 2)) (p.z (v 3)), p.Viewed t O o (v 2) (v 3) γ →
            (∀ u, γ u ≠ 0) ∧ variation γ = δ

theorem positive_turn (g : BoundAt t j a δ)
    (hw : Frame.Edge.width (t j).A a = δ)
    (hd : tileDet (t j) a < 0) (hb : δ < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi) :
    PositiveTurn t j a δ := by
  obtain ⟨hp,all⟩ := g.projected_turn
  have H := g.1
  have ht := canonical_turn H.hn (t j) (H.ha j) a hd
  rw [hw] at ht
  refine ⟨H,((Frame.Edge.width_mem (H.ha j) a).1.trans_eq hw),
    hb.1,hb.2,hw.symm,ht,g.projected_turn,hp,fun p => ?_⟩
  obtain ⟨⟨γ,hγ⟩,read⟩ := all p
  have readδ := fun η hη => (read η hη).2.2.2.2.2.trans (if_neg hd.not_gt)
  have he := (readδ γ hγ).symm.trans (read γ hγ).2.2.1
  refine ⟨he,readδ,fun o ho D seen => ?_⟩
  filter_upwards [p.clear_outer H ho D seen] with l hl
  refine ⟨fun tree => p.viewed_exists H.hn ho hl tree,fun η hη => ?_⟩
  obtain ⟨hne,eq,_⟩ := p.complete_viewed H ho hl (initial_face t j a) hη
  exact ⟨hne,eq.trans he.symm⟩

variable {V : Type} [Fintype V] [Nonempty V] {P : Pairing V}
    (M : MetricTarget P) {L : Edge P → ℝ} {s : Closed P (Real.cosh ∘ L)}
    {d : MetricSpace (Glued (gramOf_compatible (edgeMap P) _ s.pos))}
    {q : wallRegion M.n → Glued (gramOf_compatible (edgeMap P) _ s.pos)}
    (C : Kojima.Chamber (gramOf_compatible (edgeMap P) _ s.pos) d M.n q)

theorem turns_at (o : Review.NoReturn P) (sev : Seven P) (geo : Geometry P L)
    (x : BlockLift (gramOf_compatible (edgeMap P) _ s.pos) q)
    (a : Equiv.Perm Idx) (hd : tileDet (C.tile x) a < 0) :
    PositiveTurn C.tile x a
      (dihedral P (Real.cosh ∘ L) (x.base,Glue.index (a 0) (a 1))) := by
  have h := Quant.Physical.Tower.turnbound P o sev geo (x.base,Glue.index (a 0) (a 1))
  have hw : Frame.Edge.width (C.tile x).A a = dihedral P (Real.cosh ∘ L)
      (x.base,Glue.index (a 0) (a 1)) :=
    slot_read s.pos x.base (slots_base P s.pos x.base) a
  have ho : ∀ j, Ordinary (C.tile j).A := fun j => C.ordinary j.base
  refine positive_turn ?_ hw hd h
  rw [←hw]
  exact bound_at M.hn ho C.separate
    (fun j i => ⟨_,_,C.shares j i,Development.opposite C.shares ho C.separate j i⟩)
    (finite_shapes (gramOf (edgeMap P) _ s.pos) M.hn C.separate (fun j => ⟨j.base,rfl⟩)) x a (hw.trans_lt h.1)

end CFMPA.Descent.Marking.MetricTarget
#print axioms CFMPA.Descent.Marking.MetricTarget.turns_at
