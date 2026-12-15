import Lean_Code.Proofs.Quant.ActualLimit
import Lean_Code.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! R2 Theorem 1.3, first sentence, also for nonorientable pairings.
The uniqueness proof identifies the given solution after pullback. -/
namespace CFMPA.Quant
open CFMP7 CFMP7.Spec CFMP7.Realization Real
variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)

theorem geometry_cap (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    (∀ e, L e ≤ 4) ∧ (∀ v, dihedral P (cosh ∘ L) v ≤ π - 1/200) := by
  have hf := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  let f := Descent.projection P hf
  obtain ⟨hl,cl,_⟩ := g
  obtain ⟨d,hcl,hbound,hcap⟩ := oriented_capped (Cover.seven P s) (Cover.orientable P)
  have he : (cosh ∘ L) ∘ f.edge = Limits.X d :=
    closed_unique _ ((f.closed_iff (X := cosh ∘ L)).mpr cl) hcl
  constructor
  · intro e
    obtain ⟨w,rfl⟩ := f.edge_surj e
    have eq : L (f.edge w) = d w := by
      apply cosh_strictMonoOn.injOn (hl _).le (hbound w).1.le
      exact congrFun he w
    rw [eq]
    exact (hbound w).2
  · rintro ⟨t,i⟩
    obtain ⟨u,rfl⟩ := f.surj t
    change dihedral P (cosh ∘ L) (f.slot (u,i)) ≤ _
    rw [← f.angle (cosh ∘ L) (u,i),he]
    exact hcap _

theorem dihedral_lt (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (v : SlotAt T) :
    dihedral P (cosh ∘ L) v < 21331/6800 :=
  ((geometry_cap P h s g).2 v).trans_lt (by linarith only [pi_lt_d20])

theorem equation_cap (h : Review.NoReturn P) (s : Seven P)
    {L : Spec.Edge P → ℝ} (g : Equations P L) (v : SlotAt T) :
    dihedral P (cosh ∘ L) v < 21331/6800 := by
  obtain ⟨K,hK,hu⟩ := main P h s
  rw [hu L g]
  exact dihedral_lt P h s hK v

end CFMPA.Quant
