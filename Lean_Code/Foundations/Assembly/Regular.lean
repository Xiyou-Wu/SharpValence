import Lean_Code.Foundations.Shared.Spec
import Lean_Code.Foundations.Shared.Seven

noncomputable section
namespace CFMP7.Regular
open Real Spec

theorem regular_angle {x : ℝ} (hx : 0 < x) (h : x < π/3) :
    let a := cos x / (2*cos x - 1)
    1 < a ∧ 0 < Gram.delta a a a a a a ∧ Gram.angle a a a a a a = x := by
  obtain ⟨hl,hu⟩ := basic x hx h
  have ht : 0 < 2*cos x-1 := by linarith
  let a := cos x / (2*cos x - 1)
  have ha : 1 < a := (lt_div_iff₀ ht).mpr (by linarith)
  refine ⟨ha, ?_, ?_⟩
  · have e : Gram.delta a a a a a a = (a+1)^3*(3*a-1) := by unfold Gram.delta; ring
    rw [e]
    exact mul_pos (pow_pos (by linarith) _) (by linarith)
  · have e : a / (2*a-1) = cos x := by
      rw [div_eq_iff (by linarith : 2*a-1 ≠ 0)]
      have hax : a * (2*cos x - 1) = cos x := div_mul_cancel₀ _ ht.ne'
      linarith only [hax]
    have d := Gram.face_pos ha.le ha.le ha.le
    change Gram.angle a a a a a a = x
    unfold Gram.angle
    rw [← sq, Real.sqrt_sq d.le,
      show Gram.num a a a a a a / Gram.face a a a = a / (2*a-1) by
        rw [div_eq_div_iff d.ne' (by linarith)]
        unfold Gram.face Gram.num
        ring, e]
    exact Real.arccos_cos hx.le (by linarith [pi_pos])

theorem accepts_seven : 5/2 < c ∧ 0 < Gram.delta c c c c c c ∧
    7 * Gram.angle c c c c c c = 2*π := by
  obtain ⟨_,hd,he⟩ := regular_angle (x := 2*π/7) (by positivity) (by linarith [pi_pos])
  exact ⟨test7.2.2, hd, by rw [show Gram.angle c c c c c c = 2*π/7 from he]; ring⟩

theorem uniform {T : Type} [Fintype T] (P : Realization.Pairing T)
    {d : ℕ} (h : 7 ≤ d) (hd : ∀ e, degree P e = d) :
    ∃ X : Spec.Edge P → ℝ, Closed P X ∧
      ∃ hp : ∀ e, 1 < X e, Marked (Realization.gramOf_compatible (edgeMap P) X hp) := by
  have hd7 : (7 : ℝ) ≤ d := by exact_mod_cast h
  have hd0 : (0 : ℝ) < d := by linarith
  let x := 2 * π / d
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < π/3 := by
    unfold x
    rw [div_lt_iff₀ hd0]
    nlinarith [pi_pos]
  let a := cos x / (2*cos x - 1)
  obtain ⟨ha,hdel,hθ⟩ := regular_angle hx hx'
  let X : Spec.Edge P → ℝ := fun _ => a
  have hp : ∀ e, 1 < X e := fun _ => ha
  have he (s : SlotAt T) : dihedral P X s = x := hθ
  refine ⟨X, ⟨hp, ?_, ?_, ?_⟩,hp,marked_pieces _⟩
  · intro t
    unfold Realization.Ordinary
    simp only [Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 1),
      Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 2),
      Realization.edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 3),
      Realization.edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 2),
      Realization.edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 3),
      Realization.edge_gramOf _ _ _ _ (by decide : (2:Fin 4) ≠ 3)]
    exact hdel
  · intro s
    rw [he]
    exact ⟨hx,by linarith [pi_pos]⟩
  · intro e
    simp only [he, Finset.sum_const, nsmul_eq_mul, show (slots P e).card = d from hd e]
    unfold x
    field_simp

end CFMP7.Regular
