import Lean_Code.Proofs.Descent.Intrinsic
import Lean_Code.Proofs.Descent.Interpolation

/-! R2, end of §7. The ambient intrinsic distance is determined by the
distances on the immersed pieces. Around a point it suffices to compare
distances from that point, even when many boundary faces meet. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Realization CFMP7.Spec Filter Topology
open scoped unitInterval

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def Radial (f : X → Y) : Prop :=
  ∀ x : X, ∀ᶠ y in 𝓝 x, dist (f x) (f y) = dist x y

theorem radial_bound (f : C(X,Y)) (hf : Radial f) (hi : Intrinsic X) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨γ,h⟩ := hi x y ε he
  let L := dist x y + ε
  let S := {t : I | dist (f x) (f (γ t)) ≤ L * t.val}
  have closed : IsClosed S := isClosed_le
    (continuous_const.dist (f.continuous.comp γ.continuous))
    (continuous_const.mul continuous_subtype_val)
  have init : (0 : I) ∈ S := by simp [S]
  have step (a) (ha : a ∈ S ∩ Set.Ico (0 : I) 1) : S ∈ 𝓝[>] a := by
    have H := (γ.continuous.continuousAt (x := a)).eventually (hf (γ a))
    have hh : dist (f x) (f (γ a)) ≤ L * a.val := ha.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds H, self_mem_nhdsWithin] with b hb hlt
    change dist (f x) (f (γ b)) ≤ L * b.val
    apply (dist_triangle _ (f (γ a)) _).trans
    rw [hb]
    apply (add_le_add hh (h _ _ (le_of_lt hlt))).trans_eq
    dsimp [L]
    ring
  have reach : (1 : I) ∈ S :=
    (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin init step
      (Set.right_mem_Icc.mpr zero_le_one)
  simpa [S,L] using reach

theorem radial_isometry (f : X ≃ₜ Y) (hf : Radial f) (hi : Intrinsic X) (hj : Intrinsic Y) :
    Isometry f := by
  have inv : Radial f.symm := by
    intro x
    filter_upwards [(f.symm.continuous.continuousAt (x := x)).eventually
      (hf (f.symm x))] with y hy
    simpa using hy.symm
  apply Isometry.of_dist_eq
  intro x y
  refine le_antisymm (radial_bound ⟨f,f.continuous⟩ hf hi _ _) ?_
  simpa using radial_bound ⟨f.symm,f.symm.continuous⟩ inv hj (f x) (f y)

variable {T : Type} [Finite T] {A : T → Realization.Gram}

def PieceMetric (q : ∀ t : T, Piece (A t) → X) : Prop :=
  ∀ t x, ∀ᶠ y in 𝓝 x, Real.cosh (dist (q t x) (q t y)) = distCosh (A t) x.val y.val

theorem pieces_radial {q : ∀ t : T, Piece (A t) → X} (hq : ∀ t, Continuous (q t))
    (onto : ∀ x, ∃ t u, q t u = x) (f : X → Y)
    (dx : PieceMetric q) (dy : PieceMetric (fun t => f ∘ q t)) : Radial f := by
  intro x
  have step (t : T) : ∀ᶠ y in 𝓝 x, ∀ v ∈ q t ⁻¹' {y},
      dist (f x) (f (q t v)) = dist x (q t v) := by
    apply (hq t).isClosedMap.eventually_nhds_fiber
    intro u hu
    change q t u = x at hu
    subst x
    filter_upwards [dx t u,dy t u] with v hx hy
    exact (Hyperbolic.invCosh_cosh dist_nonneg).symm.trans
      ((congrArg Hyperbolic.invCosh (hy.trans hx.symm)).trans
        (Hyperbolic.invCosh_cosh dist_nonneg))
  filter_upwards [eventually_all.mpr step] with y hy
  obtain ⟨t,u,rfl⟩ := onto y
  exact hy t u rfl

theorem piece_isometry {q : ∀ t : T, Piece (A t) → X} (hq : ∀ t, Continuous (q t))
    (onto : ∀ x, ∃ t u, q t u = x) (f : X ≃ₜ Y)
    (dx : PieceMetric q) (dy : PieceMetric (fun t => f ∘ q t))
    (hi : Intrinsic X) (hj : Intrinsic Y) : Isometry f :=
  radial_isometry f (pieces_radial hq onto f dx dy) hi hj

end CFMPA.Descent.Marking
