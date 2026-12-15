import Lean_Code.Interfaces.AnnulusFinal
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover CFMPA.Quant.Axis
open scoped unitInterval Classical
variable {T : Type} [Fintype T] [Nonempty T]

/-- The normalized length, actual disks, projected turns and displacement
estimates all refer to the same tower in the same developed component.
The two complementary labels in the tower are ordered by its first flow.
For the original ordering we also give the signed turn for every projected
walk and every choice of frame, using the same unsigned bound. -/
theorem annulus_witness (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n),
        (∀ cell, (t cell).label = label r cell) ∧
        (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
        ∀ j (perm : Equiv.Perm Idx),
          let u : SlotAt T := ((base j).1,Glue.index (perm 0) (perm 1))
          ProjectedTurn t j perm (dihedral P (cosh ∘ L) u) ∧
          ∃ (w : Tower Q) (A : w.Address ↥(Labels r b)) (θ : Equiv.Perm Idx)
            (p : Poles n (A.pole true) (A.pole false)),
            θ 0 = perm 0 ∧ θ 1 = perm 1 ∧ A.Aligned t j θ ∧
            OnLift t (A.pole true) (A.pole false) A.flow ∧
            Tiled t (A.pole true) (A.pole false) ∧
            p.H = L (read P u) ∧ (∀ i, 0 < A.R p i) ∧
            (∀ i, 1 ≤ ‖A.Z p i‖ - A.R p i ∧ ‖A.Z p i‖ + A.R p i ≤ exp p.H) ∧
            (∀ i k, i ≠ k → Disjoint (Metric.ball (A.Z p i) (A.R p i))
              (Metric.ball (A.Z p k) (A.R p k))) ∧
            Displacement t (A.pole true) (A.pole false) (A.terminal 0) (A.terminal 6) p ∧
            (∃ γ : A.Completion p, p.Walk t (A.terminal 0) (A.terminal 6) γ) ∧
            (∀ γ : A.Completion p, p.Walk t (A.terminal 0) (A.terminal 6) γ →
              Sharp.cornerTurn (t j) θ (variation γ) ∧
              variation γ = (A.spokePoint p 6 / A.spokePoint p 0).arg ∧
              |variation γ| = dihedral P (cosh ∘ L) u ∧
              |variation γ| < 21331/6800 ∧ (21331:ℝ)/6800 < π) := by
  obtain ⟨Q,r,dev⟩ := actual_marked P h seven g
  refine ⟨Q,r,fun b hb => ?_⟩
  obtain ⟨n,t,labels,reads,all⟩ := dev b hb
  refine ⟨n,t,labels,reads,fun j perm => ?_⟩
  dsimp only
  obtain ⟨mark,hw⟩ := all j perm
  obtain ⟨w,A,θ,p,h0,h1,fit,lift,tiled,d,paths,turn⟩ := mark
  have cap := fun γ hγ => A.seven p lift d tiled.hn A.radial_limit A.angular_limit
    (Radial.grouped A) (γ := γ) hγ
  obtain ⟨hL,hp,hb,hd⟩ := A.disk_data p tiled.hn
  refine ⟨?_,w,A,θ,p,h0,h1,fit,lift,tiled,?_,hp,hb,hd,d,paths,fun γ hγ =>
    ⟨(turn γ hγ).1,(turn γ hγ).2.1,(turn γ hγ).2.2.1.trans hw,cap γ hγ⟩⟩
  · rw [← hw]
    apply BoundAt.projected_turn
    apply bound_at tiled.hn tiled.ha tiled.sep tiled.ac tiled.lf
    obtain ⟨γ,hγ⟩ := paths
    exact (turn γ hγ).2.2.1.symm.trans_lt (cap γ hγ).1
  apply Real.cosh_strictMonoOn.injOn hL.le (g.1 _).le
  rw [A.heights p fit,h0,h1,reads]

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.annulus_witness
