import Lean_Code.Foundations.Assembly.Lifts
import Lean_Code.Foundations.Geometry.Normals

noncomputable section
namespace CFMP7.Assembly.Lifts
open Spec Limits
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ}

theorem deg_bound (m : Lifts P U E Γ) (e : E) :
    m.deg e ≤ Fintype.card (SlotAt T) := Finset.card_le_univ _

theorem uniform_floor (h7 : Seven P) (h : m.LimitData l) (e : E) :
    Gram.degreeFloor (Fintype.card (SlotAt T)) ≤ l e := by
  refine Gram.length_floor (h7 (m.proj e)) (m.deg_bound e) _ (h.2.2.2 e)
    (h.1 e).1.le (h.1 e).2 ?_
  intro i
  have H (j) : X l (m.walk e i j) ∈ Set.Icc (1:ℝ) 32 :=
    ⟨(h.2.1 _).le, (Gram.cosh_upper (h.1 _).1.le (h.1 _).2).le⟩
  have Hδ : 0 ≤ Δ l (m.walk e i) := by
    unfold walk
    rw [rotated_delta]
    exact le_trans (by norm_num) (h.2.2.1 _)
  refine ⟨_,_,_,_,_, H 1,H 2,H 3,H 4,H 5, ?_, ?_⟩
  · unfold Δ at Hδ
    rw [m.walk_first] at Hδ
    exact Hδ
  · unfold θ
    rw [m.walk_first]
    rfl

theorem compact_lift_shapes [Nonempty T] (h7 : Seven P) (h : m.LimitData l) :
    ∃ b : ℝ, 1 < b ∧ IsCompact (Frame.columns '' Frame.shapeSet b) ∧
      ∀ u, X l ∘ m.slot u ∈ Frame.shapeSet b ∧
        Frame.columns (X l ∘ m.slot u) ∈ Frame.columns '' Frame.shapeSet b := by
  let e := Spec.read P (Classical.arbitrary T, 0)
  have hk : 7 ≤ Fintype.card (SlotAt T) := (h7 e).trans (Finset.card_le_univ _)
  have hp := Gram.degreeFloor_pos hk
  have hb := Gram.cosh_gt_one hp
  refine ⟨_,hb,Frame.compact_columns hb,fun u => ?_⟩
  suffices hh : X l ∘ m.slot u ∈ Frame.shapeSet (Real.cosh (Gram.degreeFloor
      (Fintype.card (SlotAt T)))) from ⟨hh,_,hh,rfl⟩
  refine ⟨⟨fun i => ?_,fun i => (Gram.cosh_upper (h.1 _).1.le (h.1 _).2).le⟩,h.2.2.1 u⟩
  exact le_of_not_gt fun hlt => (uniform_floor h7 h (m.slot u i)).not_gt
    ((Descent.cosh_lt (h.1 _).1.le hp.le).mp hlt)

end CFMP7.Assembly.Lifts
