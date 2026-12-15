import Lean_Code.Proofs.Descent.Nearby
import Lean_Code.Proofs.Descent.StraightTile
import Lean_Code.Proofs.Family.UniformGeneral
import Lean_Code.Proofs.Local.Equivariance

/-! R2 §3, §7. A given compact hyperbolic chamber quotient need not
come with a triangulation. Extend deck isometries by spanning the ambient
space using an interior point. Compactness gives a uniform bound on the
distance to two separated walls, hence a null ideal boundary. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
variable {W : Type} {n : W → V4} {X : Type} [TopologicalSpace X]
    {p : wallRegion n → X} {d : X → X → ℝ}

structure Chamber (n : W → V4) (p : wallRegion n → X) (d : X → X → ℝ) : Prop where
  hn : WallNormals n
  sep : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1
  cover : IsCoveringMap p
  onto : Function.Surjective p
  radial : ∀ x, ∀ᶠ y in 𝓝 x, Real.cosh (d (p x) (p y)) = -lorentz (vec x) (vec y)

namespace Chamber

theorem deck (S : Chamber n p d) (a : wallRegion n ≃ₜ wallRegion n)
    (ha : ∀ z, p (a z) = p z) (x y : wallRegion n) :
    hypDist (a x).val (a y).val = hypDist x.val y.val := by
  have H (g : wallRegion n ≃ₜ wallRegion n) (hg : ∀ z, p (g z) = p z) (u v) :
      hypDist (g u).val (g v).val ≤ hypDist u.val v.val := by
    refine distance_le g ?_ _ _
    intro z
    filter_upwards [S.radial z,(g.continuous.tendsto z).eventually (S.radial (g z))] with w h h'
    rw [hg,hg] at h'
    exact congrArg Hyperbolic.invCosh (h'.symm.trans h)
  have inv (z) : p (a.symm z) = p z := by simpa using (ha (a.symm z)).symm
  exact le_antisymm (H a ha x y) (by simpa using H a.symm inv (a x) (a y))

private theorem span_inside {K : Set H} (hi : (interior K).Nonempty) :
    Submodule.span ℝ (Set.range (fun x : K => x.val.val)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (fun x : K => x.val.val))
  have hm (x : H) (hx : x ∈ K) : x.val ∈ S := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hi
  obtain ⟨U,hu,h⟩ := isOpen_induced_iff.mp (isOpen_interior (s := K))
  have hU : x.val ∈ U := by change x ∈ Subtype.val ⁻¹' U; rwa [h]
  apply top_unique
  intro z _
  let v (t : ℝ) := x.val + t • z
  have hv : Continuous v := by unfold v; fun_prop
  have hq : Continuous (fun t => -lorentz (v t) (v t)) := by unfold lorentz; fun_prop
  have h0 : v 0 = x.val := by simp [v]
  let r (t) := (Real.sqrt (-lorentz (v t) (v t)))⁻¹
  have hq0 : -lorentz (v 0) (v 0) = 1 := by rw [h0,x.property.1,neg_neg]
  have hr : ContinuousAt r 0 := hq.sqrt.continuousAt.inv₀ (by simp [hq0])
  have he : r 0 • v 0 = x.val := by simp [r,h0,x.property.1]
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), r t • v t ∈ U :=
    (hr.smul hv.continuousAt).eventually (hu.mem_nhds (by change r 0 • v 0 ∈ U; rw [he]; exact hU))
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < v t 0 :=
    ((continuous_apply _).comp hv).continuousAt.eventually (eventually_gt_nhds
      (by rw [Function.comp_apply,h0]; exact x.property.2))
  have hp := (hq.tendsto 0).eventually (eventually_gt_nhds (by rw [hq0]; exact zero_lt_one))
  obtain ⟨t,tpos,ht',ht0,hpos⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((hh.and (ht.and hp)).filter_mono nhdsWithin_le_nhds)).exists
  have hrt : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hunit : lorentz (r t • v t) (r t • v t) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hpos.le]
    field_simp [(neg_pos.mp hpos).ne]
  let y : H := ⟨_,hunit,mul_pos hrt ht0⟩
  have hy : y ∈ interior K := by rw [← h]; exact ht'
  have hy' : r t • v t ∈ S := hm y (interior_subset hy)
  have hv' := S.smul_mem (r t)⁻¹ hy'
  rw [inv_smul_smul₀ hrt.ne'] at hv'
  have hz := S.smul_mem t⁻¹ (S.sub_mem hv' (hm x (interior_subset hx)))
  rwa [show v t = x.val + t • z from rfl,add_sub_cancel_left,inv_smul_smul₀ tpos.ne'] at hz

theorem linear (S : Chamber n p d) (u : Tile n) (a : wallRegion n ≃ₜ wallRegion n)
    (ha : ∀ z, p (a z) = p z) :
    ∃ A : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (A x) (A y) = lorentz x y) ∧
      ∀ x, A (vec x) = vec (a x) := by
  have hs : Submodule.span ℝ (Set.range (vec (n := n))) = ⊤ :=
    span_inside (walls_of_tile S.hn u).inside
  have ht : Submodule.span ℝ (Set.range (fun x => vec (a x))) = ⊤ := by
    change Submodule.span ℝ (Set.range (vec ∘ a)) = ⊤
    rw [Set.range_comp,a.surjective.range_eq,Set.image_univ,hs]
  apply gram_extension hs ht
  intro i j
  have h := (hyp_distance (a i).val (a j).val).2
  rw [S.deck a ha,(hyp_distance _ _).2] at h
  exact (neg_inj.mp h).symm

theorem null_at_infinity [CompactSpace X] (S : Chamber n p d) (u : Tile n) :
    NullAtInfinity (wallRegion n) := by
  let i := u.label 0
  let j := u.label 1
  let r (i : W) (x : wallRegion n) := -lorentz (vec x) (n i)
  have c (i) : Continuous (r i) := by
    have f : Continuous (fun x : V4 => -lorentz x (n i)) := by unfold lorentz; fun_prop
    exact f.comp (continuous_subtype_val.comp continuous_subtype_val)
  let B (D : ℝ) := {x | r i x < D ∧ r j x < D}
  have ho (D : ℝ) : IsOpen (p '' B D) := S.cover.isOpenMap _
    ((isOpen_lt (c i) continuous_const).inter (isOpen_lt (c j) continuous_const))
  have hc : univ ⊆ ⋃ D, p '' B D := by
    intro y _
    obtain ⟨x,rfl⟩ := S.onto y
    obtain ⟨D,h⟩ := exists_gt (max (r i x) (r j x))
    exact mem_iUnion.mpr ⟨D,x,max_lt_iff.mp h,rfl⟩
  obtain ⟨K,hK⟩ := isCompact_univ.elim_finite_subcover _ ho hc
  obtain ⟨D,hD⟩ := K.finite_toSet.bddAbove
  have hgap := S.sep i j (u.inj.ne (by decide : (0:Idx) ≠ 1))
  apply null_of_nearby (wall_convex n) n S.hn.1 (fun i j ne => (S.hn.2 _ _ ne).1)
    (lt_of_lt_of_le zero_lt_one (le_max_right D _)) (sub_pos.mpr hgap)
  intro x hx
  let z : wallRegion n := ⟨x,hx⟩
  obtain ⟨k,hk,y,hy,he⟩ := mem_iUnion₂.mp (hK (mem_univ (p z)))
  obtain ⟨a,ha,ea⟩ := Family.Deck.transitive S.cover y z he
  obtain ⟨A,hA,hv⟩ := S.linear u a ha
  have step (i : W) (hi : r i y < k) : ∃ l, n l = A (n i) ∧
      lorentz (n l) x.val ∈ Set.Icc (-(max D 1)) 0 := by
    obtain ⟨l,hl⟩ := wall_map S.hn S.hn u a A hA hv i
    refine ⟨l,hl,?_⟩
    rw [lorentz_swap]
    refine ⟨?_,hx _⟩
    change _ ≤ lorentz (vec z) _
    rw [hl,← ea,← hv,hA]
    exact neg_le.mp ((hi.le.trans (hD hk)).trans (le_max_left _ _))
  obtain ⟨l,hl,hl'⟩ := step i hy.1
  obtain ⟨m,hm,hm'⟩ := step j hy.2
  exact ⟨l,m,by rw [hl,hm,hA]; linarith,hl',hm'⟩

end Chamber
end CFMPA.Descent.Marking
