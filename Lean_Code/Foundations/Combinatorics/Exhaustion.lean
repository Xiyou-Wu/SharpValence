import Lean_Code.Foundations.Combinatorics.Star
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Clopen

/-! R1 lines 52–59, 624–636. Purely topological steps for the dual spine,
the exhaustion by truncated balls, and the exhaustion of a boundary component
by nested link disks. -/
namespace CFMP7.Combinatorics
open Set Function

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

structure Exhaustion (E : Type*) [TopologicalSpace E] where
  K : ℕ → Set E
  fills : ∀ x : E, ∃ n, x ∈ K n
  enters : ∀ n, K n ⊆ interior (K (n+1))
  simply : ∀ n, IsSimplyConnected (K n)

namespace Exhaustion
variable (s : Exhaustion E)

theorem mono : Monotone s.K :=
  monotone_nat_of_le_succ (fun i => (s.enters i).trans interior_subset)

theorem compact_in_layer {A : Set E} (s : Exhaustion E) (h : IsCompact A) :
    ∃ n, A ⊆ s.K n := by
  let V := fun i => interior (s.K i)
  have covers : A ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i,hi⟩ := s.fills x
    exact mem_iUnion.mpr ⟨i+1, s.enters i hi⟩
  have monoV : Monotone V := fun _ _ h => interior_mono (s.mono h)
  obtain ⟨n,hn⟩ := h.elim_directed_cover V (fun _ => isOpen_interior) covers monoV.directed_le
  exact ⟨n,hn.trans interior_subset⟩

theorem path_connected (s : Exhaustion E) : PathConnectedSpace E := by
  obtain ⟨z,_⟩ := (s.simply 0).nonempty
  refine ⟨⟨z⟩, fun x y => ?_⟩
  obtain ⟨i,hi⟩ := s.fills x
  obtain ⟨j,hj⟩ := s.fills y
  exact ((s.simply (max i j)).isPathConnected.joinedIn _
    (s.mono (le_max_left i j) hi) _ (s.mono (le_max_right i j) hj)).joined

theorem simply_connected (s : Exhaustion E) : SimplyConnectedSpace E := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨s.path_connected, fun x γ => ?_⟩
  obtain ⟨n,hn⟩ := s.compact_in_layer (isCompact_range γ.continuous)
  obtain ⟨H,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (s.simply n)).2 x γ (fun t => hn (mem_range_self t))
  exact ⟨H⟩

theorem universal {p : E → X} (s : Exhaustion E) (hp : Continuous p)
    (stars : ∀ x, Star p x) : IsCoveringMap p ∧ Surjective p ∧ SimplyConnectedSpace E :=
  ⟨(Star.covering hp stars).1,(Star.covering hp stars).2,s.simply_connected⟩

end Exhaustion

/-- On the dual spine no extra identifications survive a connected
cover over a simply connected, locally path-connected target. -/
theorem reopen [ConnectedSpace E] [SimplyConnectedSpace X] [LocPathConnectedSpace X]
    {p : E → X} (cov : IsCoveringMap p) : ∃ h : E ≃ₜ X, ⇑h = p := by
  obtain ⟨z⟩ := (inferInstance : Nonempty E)
  obtain ⟨k,⟨hk,pk⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p z) z rfl
  change p ∘ k = id at pk
  have kp : k ∘ p = id :=
    cov.eq_of_comp_eq (k.continuous.comp cov.continuous) continuous_id
      (by rw [← comp_assoc, pk, id_comp, comp_id]) z hk
  exact ⟨⟨⟨p,k,congrFun kp,congrFun pk⟩,cov.continuous,k.continuous⟩,rfl⟩

/-- Here X is the boundary with its own topology. -/
theorem link_component {D : ℕ → Set X} (nested : Monotone D)
    (disks : ∀ n, IsPreconnected (D n)) (cl : IsClopen (⋃ n, D n))
    {x : X} (hx : x ∈ ⋃ n, D n) : connectedComponent x = ⋃ n, D n := by
  refine (cl.connectedComponent_subset hx).antisymm ?_
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  intro y hy
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  exact (disks (max n m)).subset_connectedComponent (nested (le_max_left n m) hn)
    (nested (le_max_right n m) hm)

end CFMP7.Combinatorics
