import Lean_Code.Interfaces.DiskTower

/-! R2 Theorem turnbound in a developed triangulation. We use only
the finite-length control, the tiling and the grouped flow estimate.
No previous turn or dihedral cap is assumed. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.Radial CFMP7.Winding
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (seven : Seven P) (r : Relabel P (Glue.pairing Q))
    {b : T} {n : ↥(Labels r b) → V4} {t : Members Q b → Tile n}

def MarkedTurn (t : Members Q b → Tile n) (j : Members Q b) (σ : Equiv.Perm Idx) :=
  ∃ (w : Tower Q) (A : w.Address ↥(Labels r b)) (θ : Equiv.Perm Idx)
    (p : Poles n (A.pole true) (A.pole false)),
    θ 0 = σ 0 ∧ θ 1 = σ 1 ∧ A.Aligned t j θ ∧ OnLift t (A.pole true) (A.pole false) A.flow ∧
    Tiled t (A.pole true) (A.pole false) ∧
    Displacement t (A.pole true) (A.pole false) (A.terminal 0) (A.terminal 6) p ∧
    (∃ γ : A.Completion p, p.Walk t (A.terminal 0) (A.terminal 6) γ) ∧
    (∀ γ : A.Completion p, p.Walk t (A.terminal 0) (A.terminal 6) γ →
      Sharp.cornerTurn (t j) θ (variation γ) ∧
      variation γ = (A.spokePoint p 6 / A.spokePoint p 0).arg ∧
      |variation γ| = Frame.Edge.width (t j).A σ ∧
      variation γ = if 0 < Sharp.tileDet (t j) θ then -|variation γ| else |variation γ|)

include seven in
theorem marked_turn (labels : ∀ u, (t u).label = label r u)
    (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    (sep : SeparateTiles t) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    {B : ℝ} (hb : 1 ≤ B) (h : ∀ i j, OnEdge t i j → -lorentz (n i) (n j) ≤ B)
    (j : Members Q b) (σ : Equiv.Perm Idx) : MarkedTurn r t j σ := by
  obtain ⟨w,A,θ,h0,h1,fit,lift⟩ := address_at seven r labels j σ
  obtain ⟨p⟩ := A.poles hn fit
  have g := A.tiled hn ha sep ac lf fit
  refine ⟨w,A,θ,p,h0,h1,fit,lift,g,displace p g (A.face fit) hb h,A.path p g fit,?_⟩
  intro γ hγ
  rw [← Frame.Orbit.width_eq (t j).A (a := θ) (b := σ) (by rw [h0,h1])]
  exact A.branch p g fit γ hγ

variable {j : Members Q b} {σ : Equiv.Perm Idx}

theorem MarkedTurn.bound
    (h : MarkedTurn r t j σ)
    (budget : ∀ {w : Tower Q} (A : w.Address ↥(Labels r b)),
      (F A).Grouped 0.060 (0.46*0.060) Rstar Mstar) :
    Frame.Edge.width (t j).A σ < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi := by
  obtain ⟨w,A,θ,p,_,_,_,lift,g,d,⟨γ,hγ⟩,read⟩ := h
  rw [← (read γ hγ).2.2.1]
  exact A.seven p lift d g.hn A.radial_limit A.angular_limit (budget A) hγ

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.marked_turn
#print axioms CFMPA.Quant.Physical.Tower.MarkedTurn.bound
