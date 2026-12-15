import Lean_Code.Foundations.Descent.PlanePairs
import Lean_Code.Foundations.Descent.DevelopedLimit

/-! R1 §7. Use the actual slot of each lifted edge to identify its
two labelled planes. The deck map need only carry these planes onto
their prescribed targets. -/

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Realization
noncomputable section

variable {T U E Γ I : Type} [Fintype T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ} {n : I → V4}

def ReadsPair (m : Lifts P U E Γ) (l : E → ℝ) (n : I → V4) (e : E) (p : Fin 2 → I) : Prop :=
  ∃ (u : U) (A : Realization.Gram) (F : Vec →ₗ[ℝ] V4) (i j : Idx), i ≠ j ∧
    m.slot u (Glue.index i j) = e ∧ Frame.slots A = Limits.X l ∘ m.slot u ∧
    (∀ x y, lorentz (F x) (F y) = form A x y) ∧
    n (p 0) = F (Pi.single i 1) ∧ n (p 1) = F (Pi.single j 1)

private theorem read_index (A : Realization.Gram) (i j : Idx) (h : i ≠ j) :
    Frame.slots A (Glue.index i j) = edge A i j := by
  have increasing (a b : Idx) (hab : a < b) :
      Frame.slots A (Glue.index a b) = edge A a b := by
    fin_cases a <;> fin_cases b <;> first | rfl | exfalso; revert hab; decide
  rcases lt_or_gt_of_ne h with h|h
  · exact increasing i j h
  · rw [edge_swap A j i,Glue.index_symm]
    exact increasing j i h

theorem ReadsPair.product {e : E} {p : Fin 2 → I} (h : m.ReadsPair l n e p) :
    lorentz (n (p 1)) (n (p 0)) = -Limits.X l e := by
  obtain ⟨u,A,F,i,j,ne,he,hs,hF,hi,hj⟩ := h
  have x := read_index A i j ne
  rw [hs,Function.comp_apply,he,edge] at x
  rw [lorentz_swap,hi,hj,hF,x,neg_neg]
  simp [form,row,Pi.single_apply,ite_mul]

/-- The outstanding development task, pointwise in the deck move and
the lifted edge. Different connected components can have distinct K. -/
def PairDevelopment (m : Lifts P U E Γ) (l : E → ℝ) : Prop :=
  ∀ a e, ∃ (d : H → H → ℝ) (K : Set H) (f : H → H) (L : ℝ)
      (I : Type) (n : I → V4) (p q : Fin 2 → I),
    Distance d ∧ IsClosed K ∧ Convex ℝ (klein '' K) ∧ (interior K).Nonempty ∧
    (∀ i, lorentz (n i) (n i) = 1) ∧ frontier K = ⋃ i, plane (n i) ∧
    Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))) ∧
    (∀ i, ∀ x ∈ K, lorentz x.val (n i) ≤ 0) ∧ m.Covers l K n ∧
    f '' K = K ∧ 1 ≤ L ∧ LipschitzBounds d K f L ∧
    m.ReadsPair l n e p ∧ m.ReadsPair l n (m.act a e) q ∧
    ∀ i, f '' plane (n (p i)) = plane (n (q i))

variable [Nonempty T]

theorem invariant_of_pairs (rig : CrossRigidity) (h7 : Seven P) (hl : m.LimitData l)
    (h : m.PairDevelopment l) (a : Γ) (e : E) : l (m.act a e) = l e := by
  obtain ⟨d,K,f,L,I,n,p,q,hd,closed,conv,inside,hn,fr,dis,out,cov,onto,hL,hb,hp,hq,eq⟩ := h a e
  have sub (i : I) : plane (n i) ⊆ frontier K := by
    rw [fr]
    exact Set.subset_iUnion (fun i => plane (n i)) i
  have inc (i) : plane (n i) ⊆ K := (sub i).trans closed.frontier_subset
  have dom : Domain K :=
    ⟨closed,conv,inside,(plane_point (hn (p 0))).mono (sub _),I,n,hn,fr,dis⟩
  have null := null_of_lifted h7 hl conv hn inc out dis cov
  have sn : lorentz (n (p 1)) (n (p 0)) < -1 := by rw [hp.product]; linarith [hl.2.1 e]
  have sm : lorentz (n (q 1)) (n (q 0)) < -1 := by rw [hq.product]; linarith [hl.2.1 (m.act a e)]
  have he := pair_rigid (boundary_of_cross rig) hd dom null onto hL hb
    (n := n ∘ p) (m := n ∘ q) (fun _ => hn _) (fun _ => hn _) sn sm (fun _ => inc _) eq
  simp only [Function.comp_apply,hp.product,hq.product,neg_inj,Limits.X] at he
  have x := (hl.1 (m.act a e)).1.le
  have y := (hl.1 e).1.le
  exact le_antisymm (le_of_not_gt fun h' => he.not_gt ((Descent.cosh_lt y x).mpr h'))
    (le_of_not_gt fun h' => he.not_lt ((Descent.cosh_lt x y).mpr h'))

theorem closed_of_pairs (rig : CrossRigidity) (h7 : Seven P) (hl : m.LimitData l)
    (h : m.PairDevelopment l) :
    ∃ b : Spec.Edge P → ℝ, (∀ e, b (m.proj e) = l e) ∧
      (∀ e, 0 < b e ∧ b e ≤ 4) ∧ Closed P (Limits.X b) :=
  m.common_of_invariant hl (invariant_of_pairs rig h7 hl h)

end
end CFMP7.Assembly.Lifts
