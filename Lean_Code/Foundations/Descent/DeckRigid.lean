import Lean_Code.Foundations.Assembly.ActualCarpets
import Lean_Code.Foundations.Descent.AngleLiftMarked
import Lean_Code.Foundations.Descent.FillHoles
import Lean_Code.Foundations.Descent.MixedApply

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open LogDisk Real MeasureTheory

variable {I : Type} {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}

theorem Marked.complete_flux (tr : Marked L M c r b s) :
    ∃ U V : I → ℝ → ℝ, (∀ i, Image (ratio c r i) (ratio b s i) (U i) (V i)) ∧
      HasSum (fun i => flux (ratio c r i) (U i) (V i)) (2*π*(M-L)) := by
  obtain ⟨extension,cont,nonzero,agree,_,_⟩ := tr.exists_fill
  obtain ⟨rev,disp,continuous,lift⟩ := tr.angle_lift cont nonzero agree
  exact tr.flux_of_lift rev continuous lift tr.horizontal_null (tr.vertical_null continuous lift)

theorem Marked.height_eq (tr : Marked L M c r b s) : M = L := by
  letI := tr.source.countable_index
  obtain ⟨_,_,image,total⟩ := tr.complete_flux
  exact tr.rigid image total

theorem marked_product {K : Set H} {normal : I → Spec.V4} {pair : Fin 2 → I}
    {perm : Equiv.Perm I} (src : Chart K normal pair) (dst : Chart K (normal ∘ perm) pair)
    (tr : Marked src.height dst.height src.center src.rad dst.center dst.rad) :
    Spec.lorentz (normal (perm (pair 1))) (normal (perm (pair 0))) =
      Spec.lorentz (normal (pair 1)) (normal (pair 0)) := by
  obtain ⟨_,_,image,total⟩ := tr.complete_flux
  exact pair_product src dst tr image total

end CFMP7.Descent.Rigidity.WallStep

namespace CFMP7.Assembly.Lifts
open Spec

variable {T U E Γ : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {lengths : E → ℝ}

theorem DeckDevelopment.invariant (deck : m.DeckDevelopment lengths) (seven : Seven P)
    (limit : m.LimitData lengths) (move : Γ) (edge : E) : lengths (m.act move edge) = lengths edge := by
  obtain ⟨_,_,_,_,_,_,⟨transport⟩⟩ := deck.carpets seven limit move edge
  exact transport.height_eq

theorem DeckDevelopment.closed (deck : m.DeckDevelopment lengths) (seven : Seven P)
    (limit : m.LimitData lengths) :
    ∃ lower : Spec.Edge P → ℝ, (∀ edge, lower (m.proj edge) = lengths edge) ∧
      (∀ edge, 0 < lower edge ∧ lower edge ≤ 4) ∧ Closed P (Limits.X lower) :=
  m.common_of_invariant limit (deck.invariant seven limit)

end CFMP7.Assembly.Lifts
