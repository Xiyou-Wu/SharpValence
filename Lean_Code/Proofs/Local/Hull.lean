import Lean_Code.Proofs.Local.Exposure

/-! R2 §12. Closed convex hull of all developed unit truncation normals.
The support of a chamber exposes its entire affine tetrahedron and
nothing more, including among limits of convex combinations. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set Filter Topology
variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

def hull (n : I → V4) := closedConvexHull ℝ (Set.range n)
def Lower (n : I → V4) (f : V4 →ₗ[ℝ] ℝ) : Prop := ∀ z ∈ hull n, 1 ≤ f z
def face (n : I → V4) (f : V4 →ₗ[ℝ] ℝ) := {z ∈ hull n | f z = 1}
def cone (S : Set V4) := {z : V4 | ∃ c : ℝ, 0 < c ∧ c • z ∈ S}
def cell (a : Tile n) : Set V4 := a.F '' stdSimplex ℝ Idx

/-- A visible exposed three-face meeting the developed region. Its
positive cone has interior in four-space at a future hyperbolic ray.
The supporting functional is arbitrary and can be rescaled to level 1. -/
def Facet (n : I → V4) (S : Set V4) : Prop :=
  ∃ f, Lower n f ∧ S = face n f ∧ ∃ x ∈ wallRegion n, x.val ∈ interior (cone S)

theorem cell_sub (a : Tile n) : cell a ⊆ hull n := by
  rintro _ ⟨x,hx,rfl⟩
  rw [a.expansion]
  exact convex_closedConvexHull.sum_mem (fun i _ => hx.1 i) hx.2
    (fun i _ => subset_closedConvexHull ⟨_,rfl⟩)

theorem lower_of_support {f : V4 →ₗ[ℝ] ℝ} (h : ∀ i, 1 ≤ f (n i)) : Lower n f :=
  fun _ hz => closedConvexHull_min (t := {x | 1 ≤ f x})
    (by rintro _ ⟨i,rfl⟩; exact h i) (convex_halfSpace_ge f.isLinear _)
    (isClosed_le continuous_const f.continuous_of_finiteDimensional) hz

variable {p : J → V4}
theorem exposed (normals : WallNormals n) (ac : Across t ha) (hp : ∀ j, Pole (t j) (ha j) (p j))
    (hl : ∀ j, Lower n (height (p j)))
    (j : J) : cell (t j) = face n (height (p j)) := by
  ext z
  constructor
  · intro hz
    refine ⟨cell_sub _ hz,?_⟩
    obtain ⟨x,hx,rfl⟩ := hz
    rw [(hp j).height_eq]
    change ∑ i, ((t j).basis (ha j)).symm ((t j).basis (ha j) x) i = 1
    rw [LinearEquiv.symm_apply_apply,hx.2]
  · rintro ⟨hz,he⟩
    refine ⟨(t j).coord (ha j) z,⟨?_,((hp j).height_eq _).symm.trans he⟩,
      ((t j).basis (ha j)).apply_symm_apply _⟩
    intro i
    by_contra! h
    obtain ⟨k,σ,share,side⟩ := ac j i
    have q : ∃ a : Idx, a ≠ i := (by decide : ∀ i : Idx, ∃ a : Idx, a ≠ i) i
    obtain ⟨a,qa⟩ := q
    have q' : ∃ b : Idx, b ≠ i ∧ b ≠ a := by
      exact (by decide : ∀ i a : Idx, ∃ b : Idx, b ≠ i ∧ b ≠ a) i a
    obtain ⟨b,qb,qba⟩ := q'
    let y : Piece (t j).A := ⟨_,(corner_mem _ qba).1⟩
    have wy (hn : WallNormals n) : (t j).coord (ha j) ((t j).point hn y).val i = 0 := by
      rw [Tile.coord_point]
      simp [y,Realization.normalize,scale,corner,Realization.ray,qa.symm,qb.symm]
    have hn : WallNormals n := by exact normals
    exact (height_drop (hp j) (hp k) share side _ (wy hn) h).not_ge (he.trans_le (hl _ _ hz))

theorem cone_cell {a : Tile n} {h : Ordinary a.A} {z : V4}
    (hn : ∀ i, 0 ≤ a.coord h z i) (hz : z ≠ 0) : z ∈ cone (cell a) := by
  have pos : 0 < ∑ i, a.coord h z i := by
    apply Finset.sum_pos' (fun i _ => hn i)
    by_contra! ne
    apply hz
    apply (a.coord h).injective
    rw [map_zero]
    exact funext fun i => le_antisymm (ne _ (Finset.mem_univ _)) (hn _)
  let c := (∑ i, a.coord h z i)⁻¹
  refine ⟨c,inv_pos.mpr pos,c • a.coord h z,⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le)
    (hn i),?_⟩,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,c,inv_mul_cancel₀ pos.ne']
  · rw [map_smul]
    exact congrArg (c • ·) ((a.basis h).apply_symm_apply _)

end CFMPA.Kojima
