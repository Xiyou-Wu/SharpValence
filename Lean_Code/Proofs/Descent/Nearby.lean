import Lean_Code.Proofs.Descent.Strict
import Lean_Code.Foundations.Descent.WallNull

/-! Compactness gives a radius of proximity to two distinct walls,
uniform over all translates of all shapes in the finite gluing. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}

private theorem radius_one (B : Realization.Gram) (i : Idx) :
    ∃ D : ℝ, ∀ x : Piece B, -D ≤ row B (Realization.normalize B x.val) i := by
  let f (z : Vec) := row B z i
  have hf : Continuous f := by unfold f row; fun_prop
  let g (x : Piece B) := f (Realization.normalize B x.val)
  have hg : Continuous g := hf.comp (Hyperbolic.continuous_normalize B)
  obtain ⟨D,hD⟩ := (isCompact_range hg).bddBelow
  refine ⟨-D,fun x => ?_⟩
  rw [neg_neg]
  exact hD (Set.mem_range_self x)

private theorem wall_radius [Fintype T] (A : T → Realization.Gram) :
    ∃ D : ℝ, 0 < D ∧ ∀ t (x : Piece (A t)) i,
      -D ≤ row (A t) (Realization.normalize (A t) x.val) i := by
  choose D hD using fun p : T × Idx => radius_one (A p.1) p.2
  obtain ⟨C,hC⟩ := (Set.finite_range D).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t x i
  have he : D (t,i) ≤ C := hC (Set.mem_range_self (t,i))
  exact le_trans (neg_le_neg (he.trans (le_max_left _ _))) (hD (t,i) x)

private theorem wall_sep [Fintype T] (A : T → Realization.Gram) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, (A t).g 0 1 ≤ -1-δ := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t, δ < -1 - (A t).g 0 1 := by
    apply eventually_all.mpr
    intro t
    exact (eventually_lt_nhds (sub_pos.mpr ((A t).off 0 1 (by decide)))).filter_mono
      nhdsWithin_le_nhds
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ha⟩ := (hδ.and h).exists
  exact ⟨δ,hδ,fun t => by linarith [ha t]⟩

theorem null_at_infinity [Fintype T] (M : Model c d) :
    NullAtInfinity (wallRegion M.n) := by
  obtain ⟨D,hD,hr⟩ := wall_radius A
  obtain ⟨δ,hδ,hs⟩ := wall_sep A
  apply null_of_nearby (wall_convex M.n) M.n M.hn.1 (fun i j he => (M.hn.2 _ _ he).1) hD hδ
  intro x hx
  obtain ⟨k,y,rfl⟩ := M.cover x hx
  have hb (i) : lorentz (M.n ((M.t k).label i)) ((M.t k).point M.hn y).val ∈ Set.Icc (-D) 0 := by
    refine ⟨?_,by rw [lorentz_swap]; exact hx _⟩
    rw [Tile.point,(M.t k).cut]
    have aux (B : Realization.Gram) (he : B = A (M.base k)) (z : Piece B) :
        -D ≤ row B (Realization.normalize B z.val) i := by subst B; exact hr _ _ _
    exact aux _ (M.eq k) y
  exact ⟨_,_,by rw [(M.t k).product,M.eq]; exact hs _,hb 0,hb 1⟩

end CFMPA.Family.Weak.Model

namespace CFMPA.Kojima.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
variable {T : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}

theorem null_at_infinity [Fintype T] (M : Model c d) :
    NullAtInfinity (wallRegion M.n) :=
  Family.Weak.Model.null_at_infinity (c := c) (d := d)
    ⟨M.I,M.J,M.n,M.hn,M.t,M.base,M.eq,M.ord,M.sep,M.decomp.cover,M.decomp.finite,M.π,M.proj⟩

end CFMPA.Kojima.Model
