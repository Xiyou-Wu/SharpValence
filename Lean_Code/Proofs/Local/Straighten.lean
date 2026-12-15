import Lean_Code.Proofs.Local.Carpets
import Lean_Code.Proofs.Local.Classification
import Lean_Code.Proofs.Family.Uniform
import Lean_Code.Proofs.Hessian.Walls
import Lean_Code.Interfaces.Frontier

/-! R2 §12. Recover the Gram products of all pairs of walls from an
arbitrary lifted homeomorphism of the word manifolds. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.WallStep
open CFMPA.Family Set Filter Topology
variable {W U : Type} {n : W → V4} {m : U → V4}

theorem walls_of_tile (hn : WallNormals n) (a : Tile n) : Walls (wallRegion n) n :=
  ⟨wall_closed n,(wall_domain hn.1 hn.boundary.1 hn.boundary.2
    (a.inj.ne (by decide : (0:Idx) ≠ 1))).inside,hn.1,hn.frontier,hn.boundary.1,
    fun i _ hx => hx i⟩

theorem span_walls (a : Tile n) (ha : Ordinary a.A) :
    Submodule.span ℝ (Set.range n) = ⊤ := by
  apply top_unique
  intro z _
  rw [a.coord_expansion ha z]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))

theorem coarse_bridge (g : wallRegion n ≃ₜ wallRegion m)
    (h : ∃ L : ℝ, 1 ≤ L ∧ ∀ x y, hypDist (g x).val (g y).val ≤ L * (hypDist x.val y.val + 1))
    (h' : ∃ L : ℝ, 1 ≤ L ∧ ∀ x y, hypDist (g.symm x).val (g.symm y).val ≤
      L * (hypDist x.val y.val + 1)) :
    ∃ (F G : H → H) (N : ℕ), Coarse.Bridge (wallRegion n) (wallRegion m) F G N ∧
      ∀ x : wallRegion n, F x.val = (g x).val := by
  classical
  obtain ⟨L,hL,hb⟩ := h
  obtain ⟨R,hR,hr⟩ := h'
  obtain ⟨N,hN⟩ := exists_nat_gt (max L R)
  have hl := (le_max_left _ _).trans hN.le
  have hh := (le_max_right _ _).trans hN.le
  let F (x : H) := if h : x ∈ wallRegion n then (g ⟨x,h⟩).val else x
  let G (x : H) := if h : x ∈ wallRegion m then (g.symm ⟨x,h⟩).val else x
  have fe (x : wallRegion n) : F x.val = (g x).val := dif_pos x.property
  have ge (x : wallRegion m) : G x.val = (g.symm x).val := dif_pos x.property
  refine ⟨F,G,N,⟨wall_convex _,wall_convex _,?_,?_,?_,?_,?_,?_⟩,fe⟩
  · intro x hx
    simp only [F,dif_pos hx]; exact (g _).property
  · intro x hx
    simp only [G,dif_pos hx]; exact (g.symm _).property
  · intro x hx
    exact (congrArg G (fe ⟨x,hx⟩)).trans ((ge _).trans
      (congrArg Subtype.val (g.symm_apply_apply _)))
  · intro x hx
    exact (congrArg F (ge ⟨x,hx⟩)).trans ((fe _).trans
      (congrArg Subtype.val (g.apply_symm_apply _)))
  · exact_mod_cast (show 0 < (N:ℝ) by linarith)
  · intro x hx y hy
    let u : wallRegion n := ⟨x,hx⟩
    let v : wallRegion n := ⟨y,hy⟩
    have hu := hr (g u) (g v)
    rw [g.symm_apply_apply,g.symm_apply_apply] at hu
    change hypDist u.val v.val ≤ N * (hypDist (F u.val) (F v.val) + 1) ∧
      hypDist (F u.val) (F v.val) ≤ N * (hypDist u.val v.val + 1)
    rw [fe,fe]
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hh (add_nonneg (hyp_distance _ _).1 zero_le_one)),
      (hb u v).trans (mul_le_mul_of_nonneg_right hl (add_nonneg (hyp_distance _ _).1 zero_le_one))⟩

structure LinearLift (g : wallRegion n ≃ₜ wallRegion m) (q : W ≃ U)
    (L : V4 ≃ₗ[ℝ] V4) : Prop where
  iso : ∀ x y, lorentz (L x) (L y) = lorentz x y
  col : ∀ i, L (n i) = m (q i)
  plane_iff : ∀ i (x : wallRegion n), x.val ∈ plane (n i) ↔ (g x).val ∈ plane (m (q i))

theorem LinearLift.symm {g : wallRegion n ≃ₜ wallRegion m} {q : W ≃ U}
    {L : V4 ≃ₗ[ℝ] V4} (h : LinearLift g q L) : LinearLift g.symm q.symm L.symm := by
  constructor
  · intro x y; rw [← h.iso (L.symm x),L.apply_symm_apply,L.apply_symm_apply]
  · intro i; apply L.injective; rw [L.apply_symm_apply,h.col,q.apply_symm_apply]
  · intro i x; rw [h.plane_iff,g.apply_symm_apply,q.apply_symm_apply]

theorem straighten {k : ℕ} [NeZero k] {w v : Word k}
    (hk : 2 ≤ k) (M : WordSpace w) (N : WordSpace v) (S : Model M.c M.d) (T : Model N.c N.d)
    (f : Glued M.c ≃ₜ Glued N.c) (g : wallRegion S.n ≃ₜ wallRegion T.n)
    (pg : ∀ a, T.π (g a) = f (S.π a)) :
    ∃ (q : S.I ≃ T.I) (L : V4 ≃ₗ[ℝ] V4), LinearLift g q L := by
  obtain ⟨q,hq⟩ := Review.Walls.permute_all S.hn T.hn g
  obtain ⟨F,G,r,hb,hF⟩ := coarse_bridge g (uniform_lift M N S T f g pg).2
    (uniform_lift N M T S f.symm g.symm (fun x => by apply f.injective;rw [← pg,g.apply_symm_apply,f.apply_symm_apply])).2
  obtain ⟨null,sep⟩ := wall_bounds hk M S
  obtain ⟨null',sep'⟩ := wall_bounds hk N T
  have planes (i) : F '' plane (S.n i) = plane (T.n (q i)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      let a : wallRegion S.n := ⟨z,S.hn.boundary.2 i hz⟩
      exact (hF a).symm ▸ (hq i a).mp hz
    · intro hx
      let a : wallRegion T.n := ⟨x,T.hn.boundary.2 (q i) hx⟩
      refine ⟨(g.symm a).val,(hq i _).mpr ?_,(hF _).trans (congrArg Subtype.val (g.apply_symm_apply _))⟩
      rwa [g.apply_symm_apply]
  obtain ⟨j,_⟩ := S.surjective (0,0)
  obtain ⟨l,_⟩ := T.surjective (0,0)
  have sw := walls_of_tile S.hn (S.t j)
  have tw := walls_of_tile T.hn (T.t l)
  have tw' : Walls (wallRegion T.n) (T.n ∘ q) := by
    refine ⟨tw.closed,tw.inside,fun i => tw.unit _,?_,
      fun i j h => tw.disjoint (q.injective.ne h),fun i => tw.out _⟩
    rw [tw.boundary]
    exact (q.surjective.iUnion_comp (fun i => plane (T.n i))).symm
  have pr := Coarse.products hb sw tw' null null' planes sep
    (fun i j ne => sep' _ _ (q.injective.ne ne))
  have top : Submodule.span ℝ (Set.range (T.n ∘ q)) = ⊤ := by
    rw [Function.Surjective.range_comp q.surjective]
    exact span_walls _ (T.ord l)
  obtain ⟨L,iso,col⟩ := gram_extension (span_walls (S.t j) (S.ord j)) top pr
  exact ⟨q,L,iso,col,hq⟩

end CFMPA.Kojima
