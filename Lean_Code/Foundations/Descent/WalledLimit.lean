import Lean_Code.Foundations.Descent.AmbientProper
import Lean_Code.Foundations.Descent.WallDomain
import Lean_Code.Foundations.Descent.PairDescent

/-! R1 §7. Positive time orientation of the pair sums gives complete
disjoint boundary planes for the intersection of their halfspaces.
All metric, convexity and topology data then follow. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def WallNormals {I : Type} (n : I → V4) : Prop :=
  (∀ i, lorentz (n i) (n i) = 1) ∧
  ∀ i j, i ≠ j → lorentz (n i) (n j) ≤ -1 ∧ 0 < n i 0 + n j 0

theorem WallNormals.strict {I : Type} {n : I → V4} (h : WallNormals n)
    {i j : I} (ne : i ≠ j) {x : H} (hx : x ∈ plane (n i)) :
    lorentz x.val (n j) < 0 := by
  let v := n i + n j
  have hn := (h.2 i j ne).1
  have hp : 0 < v 0 := (h.2 i j ne).2
  have hq : lorentz v v ≤ 0 := by
    unfold v
    rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,lorentz_add,lorentz_add,
      h.1,h.1,lorentz_swap (n j) (n i)]
    linarith
  have hu := x.property.1
  have he : 2 * v 0 * x.val 0 * (-lorentz v x.val) +
      (x.val 0)^2 * lorentz v v - (v 0)^2 =
      (v 0 * x.val 1 - x.val 0 * v 1)^2 + (v 0 * x.val 2 - x.val 0 * v 2)^2 +
      (v 0 * x.val 3 - x.val 0 * v 3)^2 := by
    unfold lorentz at *
    linear_combination -(v 0)^2 * hu
  have hl : 0 < 2 * v 0 * x.val 0 * (-lorentz v x.val) := by
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x.val 0)) hq,sq_pos_of_pos hp,
      sq_nonneg (v 0*x.val 1-x.val 0*v 1),sq_nonneg (v 0*x.val 2-x.val 0*v 2),
      sq_nonneg (v 0*x.val 3-x.val 0*v 3)]
  have hx' := x.property.2
  have hv := neg_pos.mp (pos_of_mul_pos_right hl (by positivity))
  change lorentz x.val (n i) = 0 at hx
  unfold v at hv
  rw [lorentz_add,lorentz_swap (n i) x.val,hx,zero_add,lorentz_swap] at hv
  exact hv

theorem WallNormals.boundary {I : Type} {n : I → V4} (h : WallNormals n) :
    Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))) ∧
    ∀ i, plane (n i) ⊆ wallRegion n := by
  refine ⟨fun i j ne => Set.disjoint_left.mpr fun x hx hy => (h.strict ne hx).ne hy,?_⟩
  intro i x hx j
  by_cases e : i = j
  · subst j; exact (show lorentz x.val (n i) = 0 from hx).le
  · exact (h.strict e hx).le

theorem WallNormals.frontier {I : Type} {n : I → V4} (h : WallNormals n) :
    _root_.frontier (wallRegion n) = ⋃ i, plane (n i) := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => ?_)
  · intro x hx
    by_contra he
    apply hx.2
    apply wall_interior h.1 (fun _ _ h' => (h.2 _ _ h').1)
    intro k
    exact ((wall_closed n).frontier_subset hx k).lt_of_ne
      (fun he' => he (Set.mem_iUnion.mpr ⟨k,he'⟩))
  · intro x hx
    exact ⟨subset_closure (h.boundary.2 i hx),wall_not_int (h.1 _) hx⟩

end
end CFMP7.Descent.Rigidity

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity
noncomputable section

theorem walls_complete {I : Type} (n : I → V4) :
    CompleteSpace {x : Model // x.pt ∈ wallRegion n} :=
  ((wall_closed n).preimage model_inverse).isComplete.completeSpace_coe

variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ}

/-- It suffices to realize the blocks in the intersection of their
marked halfspaces. The ambient distance, domain and boundary are forced. -/
theorem pairs_of_walls (hl : m.LimitData l)
    (h : ∀ a e, ∃ (I : Type) (n : I → V4) (f : H → H) (L : ℝ) (p q : Fin 2 → I),
      WallNormals n ∧ m.Covers l (wallRegion n) n ∧ f '' wallRegion n = wallRegion n ∧
      1 ≤ L ∧ LipschitzBounds hypDist (wallRegion n) f L ∧
      m.ReadsPair l n e p ∧ m.ReadsPair l n (m.act a e) q ∧
      ∀ i, f '' plane (n (p i)) = plane (n (q i))) :
    m.PairDevelopment l := by
  intro a e
  obtain ⟨I,n,f,L,p,q,hn,hc,onto,hL,hb,hp,hq,hw⟩ := h a e
  have ne : p 1 ≠ p 0 := by
    intro he
    have hh := hp.product
    rw [he,hn.1] at hh
    linarith [hl.2.1 e]
  have dom := wall_domain hn.1 hn.boundary.1 hn.boundary.2 ne
  exact ⟨hypDist,wallRegion n,f,L,I,n,p,q,hyp_distance,dom.closed,dom.convex,
    dom.inside,hn.1,hn.frontier,hn.boundary.1,fun i _ hx => hx i,hc,onto,hL,hb,hp,hq,hw⟩

end
end CFMP7.Assembly.Lifts
