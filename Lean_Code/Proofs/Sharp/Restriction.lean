import Lean_Code.Proofs.Sharp.Component
import Lean_Code.Interfaces.UniformCover

/-! Continuation on the double restricts to a covering of the original
copy, with exact metrics on whole neighbourhoods. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

namespace Sheet
variable {Y Z : Type} [MetricSpace Y] [MetricSpace Z] {i : Y → Z} {p : Model → Z}
    {r : ℝ} {C : Set H} (S : Sheet i p r C)

def ident (C : Set H) : C ≃ₜ (Model.pt ⁻¹' C) where
  toFun x := ⟨identifyH x.val,x.property⟩
  invFun x := ⟨x.val.pt,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (identifyH_continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (model_inverse.comp continuous_subtype_val).subtype_mk _

include S in
theorem restriction [ConnectedSpace Y] :
    ∃ q : C → Y, IsCoveringMap q ∧ Function.Surjective q ∧
      (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
        Real.cosh (dist (q y) (q z)) = -lorentz y.val.val z.val.val) ∧
      ∀ x, i (q x) = p (identifyH x.val) := by
  let X := ↥(Model.pt ⁻¹' C)
  letI : Nonempty X := by
    obtain ⟨x,hx⟩ := S.connected.1
    exact ⟨⟨identifyH x,hx⟩⟩
  have H (x : X) : ∃ y, i y = p x.val := S.sub (show x.val.pt ∈ C from x.property)
  choose q hq using H
  have iso (x : X) {s : ℝ} (hs : s ≤ r) (u : X) (hu : u ∈ ball x s)
      (v : X) (hv : v ∈ ball x s) : dist (q u) (q v) = dist u v := by
    rw [← S.iso.dist_eq,hq,hq]
    exact (S.full x.val).2 _ (ball_subset_ball hs hu) _ (ball_subset_ball hs hv)
  have hh (y : Y) : ∃ s : ℝ, 0<s ∧ ∀ x : X, dist (q x) y < s →
      BijOn q (ball x s) (ball (q x) s) ∧
      ∀ u ∈ ball x s, ∀ v ∈ ball x s, dist (q u) (q v) = dist u v := by
    obtain ⟨s,hs,h,hu⟩ := S.radius y
    have hs' : s ≤ r := by linarith
    refine ⟨s,hs,?_⟩
    intro x hx
    refine ⟨⟨?_,?_,?_⟩,iso x hs'⟩
    · intro u hv
      rw [mem_ball,iso x hs' u hv x (mem_ball_self hs)]
      exact hv
    · intro u hv v hw e
      exact dist_eq_zero.mp (by rw [← iso x hs' _ hv _ hw,e,dist_self])
    intro u hv
    have hi : i u ∈ ball (p x.val) s := by
      rw [mem_ball,← hq,S.iso.dist_eq]
      exact hv
    obtain ⟨v,hw,he⟩ := ((S.full x.val).shrink S.pos hs').1.surjOn hi
    have hxy : dist (p x.val) (i y) < s := by rw [← hq,S.iso.dist_eq];exact hx
    have hvC := S.move (x:=x.val) x.property hs h hu hxy (w:=v) hw ⟨u,he.symm⟩
    exact ⟨⟨v,hvC⟩,hw,S.iso.injective ((hq _).trans he)⟩
  obtain ⟨cov,sur⟩ := uniform_cover q hh
  refine ⟨q ∘ ident C,cov.comp_homeomorph _,sur.comp (ident C).surjective,?_,fun x => hq _⟩
  intro x
  refine ⟨(ident C) ⁻¹' ball (ident C x) r,
    (ident C).continuous.continuousAt (ball_mem_nhds _ S.pos),?_⟩
  intro y hy z hz
  rw [Function.comp_apply,Function.comp_apply,iso (ident C x) le_rfl _ hy _ hz]
  exact (hyp_distance _ _).2

end Sheet
end CFMPA.Development
