import Lean_Code.Foundations.Geometry.SeamFiber
import Mathlib.Topology.Homotopy.Lifting

/-! R2, lines 1828 and 1843–1851. Marked homeomorphisms preserve the
cut/lateral stratification on each piece and the boundary of the quotient.
A local isometric homeomorphism homotopic to a homeomorphism is one-sheeted
and preserves the intrinsic distances. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel
open scoped unitInterval ENNReal

section Pieces
variable {T : Type} {P : Pairing T} {G H : T → Realization.Gram}
    (p : Compatible P G) (q : Compatible P H)

theorem cells (t : T) (x : Piece (G t)) :
    let y := blockHomeomorph (G t) (H t) x
    gluedHomeomorph p q (point p t x) = point q t y ∧
    (∀ i, y.val i = 0 ↔ x.val i = 0) ∧
    (∀ i, row (H t) y.val i = 0 ↔ row (G t) x.val i = 0) :=
  ⟨rfl,fun _ => change_zero_iff _ x.property,fun _ => change_cut_iff _ x.property⟩

theorem boundary_iff (z : Glued p) :
    gluedHomeomorph p q z ∈ boundary q ↔ z ∈ boundary p := by
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep z
  change point q t (blockHomeomorph (G t) (H t) x) ∈ boundary q ↔
    point p t x ∈ boundary p
  rw [point_boundary,point_boundary]
  exact exists_congr fun _ => change_cut_iff _ x.property

theorem marked_pair :
    ∃ h : Glued p ≃ₜ FixedCore P,
      (∀ x : Pieces G, h (Quot.mk (Seam p) x) =
        Quot.mk (Seam (standard_compatible P)) (overall G (fun _ => standard) x)) ∧
      h ⁻¹' boundary (standard_compatible P) = boundary p :=
  ⟨fixedCoreHomeomorph p,fixedCore_marked p,
    Set.ext fun z => boundary_iff p (standard_compatible P) z⟩

end Pieces

section Cover
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : C(X,Y)}

/-- Lifting the homotopy from g to the homeomorphism gives a continuous
section. Uniqueness of lifts makes this section a two-sided inverse. -/
theorem one_sheet [ConnectedSpace X] (h : X ≃ₜ Y)
    (cov : IsCoveringMap g) (H : g.Homotopy (⟨h,h.continuous⟩ : C(X,Y))) :
    Function.Bijective g := by
  have H0 : ∀ a, H.toContinuousMap (0,a) = g (ContinuousMap.id X a) := H.apply_zero
  let L := cov.liftHomotopy H.toContinuousMap (ContinuousMap.id X) H0
  let k := fun y => L (1,h.symm y)
  have hk : Continuous k := L.continuous.comp (continuous_const.prodMk h.symm.continuous)
  have hg (y : Y) : g (k y) = y := by
    exact (congrFun (cov.liftHomotopy_lifts H.toContinuousMap (ContinuousMap.id X) H0)
      (1,h.symm y)).trans ((H.apply_one _).trans (h.apply_symm_apply _))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have inv : k ∘ g = id := cov.eq_of_comp_eq (hk.comp g.continuous) continuous_id
    (funext fun a => hg (g a)) (k (g x)) (congrArg k (hg _))
  exact ⟨Function.LeftInverse.injective (g := k) (fun a => congrFun inv a),
    fun y => ⟨k y,hg y⟩⟩

theorem compact_cover [CompactSpace X] [T2Space X] [T2Space Y]
    (loc : IsLocalHomeomorph g) : IsCoveringMap g := by
  intro y
  apply IsEvenlyCovered.of_openPartialHomeomorph g.continuous
  intro x _
  obtain ⟨e,hx,he⟩ := loc x
  exact ⟨e,hx,he.symm⟩

end Cover

section Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def LocallyIsometric (f : X → Y) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, ∀ v ∈ U, dist (f u) (f v) = dist u v

/-- For every positive tolerance there is a path with Lipschitz constant
bounded by the distance plus that tolerance. -/
def Intrinsic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y,
    ∀ a b : I, a ≤ b → dist (γ a) (γ b) ≤ (dist x y + ε) * (b.val - a.val)

theorem path_bound {f : X → Y} (hf : LocallyIsometric f) {x y : X} (γ : Path x y)
    (L : ℝ) (hl : ∀ a b : I, a ≤ b → dist (γ a) (γ b) ≤ L * (b.val - a.val)) :
    dist (f x) (f y) ≤ L := by
  choose U hU hmem hdist using hf
  obtain ⟨t,t0,mono,⟨n,hn⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x => (hU x).preimage γ.continuous)
      (fun a _ => Set.mem_iUnion.mpr ⟨γ a,hmem _⟩)
  have bd := dist_le_range_sum_dist (fun i => f (γ (t i))) n
  rw [t0,hn _ le_rfl,γ.source,γ.target] at bd
  refine bd.trans ((Finset.sum_le_sum (g := fun i =>
    L * ((t (i+1)).val - (t i).val)) ?_).trans_eq ?_)
  · intro i _
    obtain ⟨x,hx⟩ := sub i
    have le := mono (Nat.le_succ i)
    rw [hdist x _ (hx ⟨le_rfl,le⟩) _ (hx ⟨le,le_rfl⟩)]
    exact hl _ _ le
  · rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => (t i).val),t0,hn _ le_rfl]
    simp

theorem nonexpanding {f : X → Y} (hf : LocallyIsometric f) (dx : Intrinsic X) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨γ,b⟩ := dx x y ε he
  exact path_bound hf γ _ b

theorem intrinsic_eq (f : X ≃ₜ Y) (hf : LocallyIsometric f)
    (dx : Intrinsic X) (dy : Intrinsic Y) (x y : X) :
    dist (f x) (f y) = dist x y := by
  have hi : LocallyIsometric f.symm := by
    intro z
    obtain ⟨U,hu,hz,he⟩ := hf (f.symm z)
    refine ⟨f.symm ⁻¹' U,hu.preimage f.symm.continuous,hz,?_⟩
    intro u h v hv
    simpa using (he (f.symm u) h (f.symm v) hv).symm
  refine le_antisymm (nonexpanding hf dx x y) ?_
  simpa using nonexpanding hi dy (f x) (f y)

theorem straightening [CompactSpace X] [ConnectedSpace X] (h : X ≃ₜ Y) (g : C(X,Y))
    (loc : IsLocalHomeomorph g) (iso : LocallyIsometric g)
    (H : (⟨h,h.continuous⟩ : C(X,Y)).Homotopy g) (dx : Intrinsic X) (dy : Intrinsic Y) :
    Function.Bijective g ∧ Isometry g := by
  have bij := one_sheet h (compact_cover loc) H.symm
  exact ⟨bij,Isometry.of_dist_eq (intrinsic_eq (loc.toHomeomorphOfBijective bij) iso dx dy)⟩

end Metric
end CFMPA.Descent.Marking
