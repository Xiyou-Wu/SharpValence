import Lean_Code.Interfaces.DiskBranch
import Lean_Code.Proofs.Cover.RadialFlow

/-! R2 Proposition annulus, seven-specialization. The radial moves
and the angular budget are now on one and the same set of actual disks. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Axis CFMPA.Radial CFMP7.Winding
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V J : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} (A : w.Address V)
  {n : V → V4} {t : J → Tile n} (p : Poles n (A.pole true) (A.pole false))
  (lift : OnLift t (A.pole true) (A.pole false) A.flow)
  (d : Displacement t (A.pole true) (A.pole false) (A.terminal 0) (A.terminal 6) p)
  (hn : WallNormals n) (hr : ∀ s : Bool, A.massLimit (some s.toNat) Rstar)
include lift d hn hr

theorem moves (s u j) (h : 0 < (F A).plain s u j ∨
    ∃ i k, (F A).apex s i = u ∧ (F A).endpt i k = j) :
    let v := (F A).loc s u
    Annulus.Flow.along p.H s (A.laterTime p v) ≤
      A.laterWidth p v + 2 * ∑' i, (F A).incoming s u i * A.laterWidth p i ∧
    Annulus.cylinder (A.spokeTime p j) (A.spokePoint p j) (A.laterTime p v) (A.laterPoint p v) ≤
      A.laterWidth p v + A.spokeWidth p j + 2 * ∑' i, (F A).outgoing s u j i * A.laterWidth p i := by
  obtain ⟨hl,hu⟩ := Radial.moves A s u j h
  exact ⟨A.incoming p lift d (hr s) hl,A.outgoing p lift d hn (hr s) hu⟩

theorem seven (ha : A.massLimit none Astar)
    (grp : (F A).Grouped 0.060 (0.46*0.060) Rstar Mstar)
    {γ : A.Completion p} (hγ : p.Walk t (A.terminal 0) (A.terminal 6) γ) :
    |variation γ| < 21331/6800 ∧ (21331:ℝ)/6800 < Real.pi := by
  obtain ⟨hL,hp,hb,hd⟩ := A.disk_data p hn
  exact Radial.seven_annulus (F A) grp rfl (masses _ rfl (fun _ => rfl) rfl (fun _ => rfl)) rfl
    (A.Z p) (A.R p) hL hp hb hd A.angularMass A.angular_nonneg (A.angular_square ha)
    (A.angle_route p lift d ha hγ) (A.moves p lift d hn hr)

end CFMPA.Quant.Physical.Tower.Address
#print axioms CFMPA.Quant.Physical.Tower.Address.seven
