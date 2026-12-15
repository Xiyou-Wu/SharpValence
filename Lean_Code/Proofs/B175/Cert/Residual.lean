import Lean_Code.Proofs.B175.Cert.Bound
import Lean_Code.Proofs.B175.Cert.Proof

/-! R2 sharpness. Use the actual slot reindexing lemma for the connected
example. The only required input beyond that interface is valence ≥ 6. -/
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175 CFMP7 CFMP7.Spec CFMPA.Global Real

theorem residual (P : Realization.Pairing (Fin 175)) (weightId : Edge P → Label)
    (weight_read : ∀ t i, weightId (read P (t,i)) = proj (drop t) i)
    (sum_rule : ∀ (e : Edge P) (V : Base → Fin 6 → ℝ),
      (∑ s ∈ slots P e, V (drop s.1) s.2) =
      ∑ n : Fin (deg (weightId e)), V (pick (weightId e) n).1 (pick (weightId e) n).2)
    [Fintype (Edge P)] (h : ∀ e, 6 ≤ degree P e) :
    (∑ e, |theta P (CFMPA.B175.C0 ∘ weightId) e - 2*π|) < 1/10^14 :=
  total P weightId weight_read sum_rule allrows totals h

end CFMPA.B175.Cert

#print axioms CFMPA.B175.Cert.residual
