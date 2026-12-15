import Lean_Code.Proofs.Volume.All
import Lean_Code.Proofs.Distribution
import Lean_Code.Interfaces.Locality

namespace CFMPA
open CFMP7 CFMP7.Realization CFMP7.Spec
theorem all_orders :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (P : Pairing U) [Fintype (Edge P)],
    (∀ e, M ≤ (degree P e : ℝ)) → ∀ L, Geometry P L →
      Volume.Series.Expansion P L Oct.v8 (physical P L) C := by
  obtain ⟨M,C,hM,hC,h⟩ := Volume.Series.all_orders
  refine ⟨M,C,hM,hC,?_⟩
  intro T inst P inst' hm L g
  rw [← normalized P g]
  exact h P hm L (geometry_equations P g) _
end CFMPA
