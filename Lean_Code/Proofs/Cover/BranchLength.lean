import Lean_Code.Proofs.Cover.BranchSum
import Lean_Code.Proofs.LengthBudget

/-! R2 §8, lines 1862–1885. Sum displacement over all d branches of
a seed star in an actual development and apply the disk packing bound. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis Real Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T W : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

namespace Address
variable {w : Tower Q} {x y : (w.stage 0).V} {d : ℕ} {r : Belt (w.stage 0).ball x y d}
    (a : w.Address W) (c : r.Circuit)


theorem angular_length {n : W → V4} {u v : W} (p : Poles n u v) (hn : WallNormals n)
    (bound : π ≤ ∑' z, a.totalMass c z * p.ψ z) :
    2.98 < d*p.H ∧ π^2/(2*(1+Astar)) ≤ d*p.H := by
  let S := {z | Off u v z}
  refine LengthBudget.lower (d := (d:ℝ)) (ι := ↥S)
    (z := fun i => p.z i.val) (r := fun i => p.radius i.val)
    (by exact_mod_cast r.large) p.height.1
    (fun i => p.radius_pos hn _) (fun i => p.band hn i.property)
    (fun i j ne => p.apart_disks hn i.property j.property (fun e => ne (Subtype.ext e)))
    (fun i => a.totalMass c i.val) (fun i => a.total_nonneg c i.val) ?_ ?_
  · intro s
    have H := a.total_square c (s.map (Function.Embedding.subtype S))
    rw [sum_map] at H
    exact H
  have sub : Function.support (fun z => a.totalMass c z * p.ψ z) ⊆ S := by
    intro z hz
    change a.totalMass c z * p.ψ z ≠ 0 at hz
    by_contra he
    have no : ¬ Off u v z := he
    simp [Poles.ψ,Poles.h,no,spread] at hz
  rw [←tsum_subtype_eq_of_support_subset sub] at bound
  refine bound.trans_eq (tsum_congr fun i => ?_)
  rw [Poles.ψ,Poles.h,if_pos (show Off u v i.val from i.property)]
  rfl

end Address

theorem branch_length (w : Tower Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
    {n : ↥(Labels rel w.componentRoot) → V4} {t : Members Q w.componentRoot → Tile n}
    (labels : ∀ u, (t u).label = label rel u) (hn : WallNormals n)
    {C : ℝ} (hc : 1 ≤ C) (h : ∀ i j, OnEdge t i j → -lorentz (n i) (n j) ≤ C)
    {x y : (w.stage 0).V} (star : SeedStar.Single (w.stage 0).ball x y)
    {d : ℕ} (r : Belt (w.stage 0).ball x y d)
    (p : Poles n ((w.address seven rel).code 0 y) ((w.address seven rel).code 0 x))
    (turns : 2*π ≤ ∑ i : Fin d, p.turn ((w.address seven rel).code 0 (r.p (nxt d i.val)))
      ((w.address seven rel).code 0 (r.p i.val))) :
    2.98 < d*p.H ∧ π^2/(2*(1+Astar)) ≤ d*p.H := by
  let a := w.address seven rel
  obtain ⟨c⟩ := r.circuit (w.stage 0).ok (w.stage 0).long star
  apply a.angular_length c p hn
  refine a.sufficient c p.ψ (p.psi_nonneg hn) (p.charges hn).2 _ turns ?_
  intro i
  let f := c.start i
  let A := a.reseed f
  have onL : OnLift t (a.code 0 y) (a.code 0 x) A.flow :=
    (w.reseed f).onLift seven rel labels y x
  have E := p.angular hn ((a.code 0).injective.ne star.axis.1.symm) hc onL.layers
    (fun _ _ => h _ _ (onL.links _ _)) (A.good none) (A.square none angular_budget)
    (A.angle_src (w.reseed f)) Address.angle_unit
  change p.turn (a.code 0 (c.start i).ang.c) (a.code 0 (c.start i).ang.d) ≤
    p.ψ (a.code 0 (c.start i).ang.c) + p.ψ (a.code 0 (c.start i).ang.d) +
      2 * ∑' v, a.angular (c.start i) v * p.ψ v at E
  rw [c.first,c.last] at E
  exact E

end CFMPA.Quant.Physical.Tower

