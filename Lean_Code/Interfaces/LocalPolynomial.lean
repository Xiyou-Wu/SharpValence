import Lean_Code.Proofs.Hessian.Polynomial
import Lean_Code.Interfaces.Locality

/-! R2 vol:all. The homogeneous polynomial can be written over only
the variables in the radius k incidence neighbourhood. -/
noncomputable section
namespace CFMPA.Volume.Series
open MvPolynomial CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)

theorem mem_withinSteps (k : ℕ) (e : Edge P) : e ∈ withinSteps P k e := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (degree_pos P e)
    refine ⟨s,hs,s.2,?_⟩
    change e ∈ withinSteps P k (read P s)
    rwa [(Finset.mem_filter.mp hs).2]

theorem local_polynomial (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (k : ℕ) (e : Edge P) :
    ∃ p : MvPolynomial (withinSteps P k e) ℝ, p.IsHomogeneous k ∧
      ∀ Y, MvPolynomial.eval (fun b => Y b.val) p = w P ψ Y k e := by
  let D := withinSteps P k e
  let r : Edge P → D := fun b => if h : b ∈ D then ⟨b,h⟩ else ⟨e,mem_withinSteps P k e⟩
  obtain ⟨q,hq,ev⟩ := w_polynomial P ψ k e
  refine ⟨rename r q,?_,?_⟩
  · have H := hq.aeval (fun b => (X (r b) : MvPolynomial D ℝ))
      (fun _ => isHomogeneous_X _ _)
    rw [one_mul] at H
    exact H
  intro Y
  rw [eval_rename,ev]
  exact w_eqOn ψ (fun b hb => by simp only [Function.comp_apply,r,dif_pos (show b ∈ D from hb)])

end CFMPA.Volume.Series
#print axioms CFMPA.Volume.Series.local_polynomial
