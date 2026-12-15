import Lean_Code.Foundations.Assembly.Lifts

noncomputable section
namespace CFMP7.Assembly
open Spec Limits Filter
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}

def baseSlot (P : Realization.Pairing T) (t : T) (i : Fin 6) := Spec.read P (t,i)

theorem ordinary_of_delta {d : Edge P → ℝ} (pos : ∀ i, 1 < X d i)
    (hd : ∀ t, 0 < Δ d (baseSlot P t)) (t : T) :
    Realization.Ordinary (Realization.gramOf (edgeMap P) (X d) pos t) := by
  unfold Realization.Ordinary
  simp only [Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 1),
    Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 2),
    Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 3),
    Realization.edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 2),
    Realization.edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 3),
    Realization.edge_gramOf _ _ _ _ (by decide : (2:Fin 4) ≠ 3)]
  exact hd t

namespace Lifts
variable (m : Lifts P U E Γ)

theorem closed_of_limit {l : E → ℝ} (hl : m.LimitData l) {d : Edge P → ℝ}
    (h : ∀ e, d (m.proj e) = l e) : Closed P (X d) := by
  have he (e) : X d (m.proj e) = X l e := congrArg Real.cosh (h e)
  have hp (x) : 1 < X d x := by
    obtain ⟨e, rfl⟩ := m.onto x
    rw [he]
    exact hl.2.1 _
  have hd (t) : 0 < Δ d (baseSlot P t) := by
    obtain ⟨u, rfl⟩ := m.blockOnto t
    have H (i) : X d (baseSlot P (m.block u) i) = X l (m.slot u i) := by
      unfold baseSlot
      rw [← m.reads, he]
    unfold Δ
    simp only [H]
    exact lt_of_lt_of_le (by norm_num) (hl.2.2.1 u)
  refine ⟨hp,ordinary_of_delta hp hd,?_,?_⟩
  · intro s
    have hΔ : 0 < Δ d (baseSlot P s.1 ∘ rotate s.2) := by
      rw [rotated_delta]
      exact hd s.1
    exact Gram.angle_mem (hp _) (hp _).le (hp _).le (hp _).le (hp _).le hΔ
  · intro x
    obtain ⟨e,rfl⟩ := m.onto x
    have H (i : Fin (m.deg e)) :
        θ l (m.walk e i) = dihedral P (X d) (m.order e i).val := by
      unfold θ
      simp only [← he, m.walk_proj]
      rfl
    have sum := hl.2.2.2 e
    simp only [H] at sum
    rw [← Finset.sum_attach]
    exact ((Equiv.sum_comp (m.order e)
      (fun s => dihedral P (X d) s.val)).symm.trans sum)

theorem common_of_invariant {l : E → ℝ} (hl : m.LimitData l)
    (hi : ∀ g e, l (m.act g e) = l e) :
    ∃ d : Edge P → ℝ, (∀ e, d (m.proj e) = l e) ∧
      (∀ e, 0 < d e ∧ d e ≤ 4) ∧ Closed P (X d) := by
  obtain ⟨d,h,_⟩ := Descent.length_descent m.proj m.onto m.act m.trans l hi
  refine ⟨d,h,?_,m.closed_of_limit hl h⟩
  intro x
  obtain ⟨e,rfl⟩ := m.onto x
  rw [h]
  exact hl.1 e

end Lifts
end CFMP7.Assembly
