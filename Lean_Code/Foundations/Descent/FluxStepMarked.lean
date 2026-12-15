import Lean_Code.Foundations.Descent.FluxStepMap
import Lean_Code.Foundations.Descent.WallStep

namespace CFMP7.Descent.Rigidity.WallStep
open Spec LogDisk Real MeasureTheory
noncomputable section

variable {I : Type} {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ} {v : ℂ → ℝ}

theorem Marked.flux_of_lift (tr : Marked L M c r b s) (rev : Bool)
    (hv : ContinuousOn v (Residue L c r))
    (lift : ∀ x y, site x y ∈ Residue L c r →
      site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y)))
    (hh : volume (mixedH (Residue L c r) (radial tr.map)) = 0)
    (vh : volume (mixedV (Residue L c r) v) = 0) :
    ∃ U V : I → ℝ → ℝ, (∀ i, Image (ratio c r i) (ratio b s i) (U i) (V i)) ∧
      HasSum (fun i => flux (ratio c r i) (U i) (V i)) (2*π*(M-L)) :=
  tr.source.flux_of_lift tr.target tr.continuous tr.image tr.sides tr.circles rev hv lift hh vh

theorem pair_product_of_lift {K : Set H} {n : I → V4} {p : Fin 2 → I} {perm : Equiv.Perm I}
    (src : Chart K n p) (dst : Chart K (n ∘ perm) p)
    (tr : Marked src.height dst.height src.center src.rad dst.center dst.rad)
    (rev : Bool) (hv : ContinuousOn v src.trace)
    (lift : ∀ x y, site x y ∈ src.trace →
      site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y)))
    (hh : volume (mixedH src.trace (radial tr.map)) = 0)
    (vh : volume (mixedV src.trace v) = 0) :
    lorentz (n (perm (p 1))) (n (perm (p 0))) = lorentz (n (p 1)) (n (p 0)) := by
  obtain ⟨_,_,im,total⟩ := tr.flux_of_lift rev hv lift hh vh
  exact pair_product src dst tr im total

end
end CFMP7.Descent.Rigidity.WallStep

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity.WallStep Descent.LogDisk Realization Real MeasureTheory

theorem MarkedCarpets.closed_of_lifts {T U E Γ : Type} [Fintype T] [Nonempty T]
    {P : Realization.Pairing T} {m : Lifts P U E Γ} {l : E → ℝ}
    (h : m.MarkedCarpets l) (hl : m.LimitData l)
    (lifts : ∀ {I : Type} [Countable I] {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}
      (tr : Marked L M c r b s), ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (Residue L c r) ∧
        (∀ x y, site x y ∈ Residue L c r →
          site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y))) ∧
        volume (mixedH (Residue L c r) (radial tr.map)) = 0 ∧ volume (mixedV (Residue L c r) v) = 0) :
    ∃ b : Spec.Edge P → ℝ, (∀ e, b (m.proj e) = l e) ∧
      (∀ e, 0 < b e ∧ b e ≤ 4) ∧ Closed P (Limits.X b) := by
  apply h.closed hl
  intro I inst L M c b r s tr
  obtain ⟨rev,v,hv,lift,hh,vh⟩ := lifts tr
  exact tr.flux_of_lift rev hv lift hh vh

end CFMP7.Assembly.Lifts
