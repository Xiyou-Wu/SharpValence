import Lean_Code.MainTheorem
import Lean_Code.Proofs.Global.Potential
import Lean_Code.Proofs.Quant.Dihedral
import Lean_Code.Proofs.Local.Asymptotic

noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization Global

variable {T : Type} [Fintype T] (P : Pairing T)

/-- Proposition 2.1: no assumption about the existence of the potential. -/
theorem minimum [Fintype (Spec.Edge P)] (b : ℝ) {L : Spec.Edge P → ℝ} (g : Equations P L)
    (K : Spec.Edge P → ℝ) (hk : ∀ i, 0 ≤ K i) :
    energy P (cov b) L ≤ energy P (cov b) K :=
  energy_min P (cov_convex b) (cov_deriv b) g.1 g.2 K hk

theorem obstruction [Fintype (Spec.Edge P)] (b : ℝ) {L : Spec.Edge P → ℝ}
    (g : Geometry P L) :
    (∀ K, Equations P K → K = L) ∧
    IsMinOn (energy P (cov b)) {K | ∀ e, 0 ≤ K e} L :=
  ⟨fun _ h => rigidity P g h, fun K hk => minimum P b (geometry_equations P g) K hk⟩

theorem uniform_lengths :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ {T : Type} [Fintype T] [Nonempty T] (P : Pairing T) (m : ℝ),
      Review.NoReturn P → Seven P → M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) →
      ∃ L, Geometry P L ∧
        (∀ v, dihedral P (Real.cosh ∘ L) v < 21331/6800) ∧
        ∀ e, |L e / Local.ell P e - (1 + Local.correction P (Local.ell P) e)| ≤ C / m^4 := by
  obtain ⟨M,C,hM,hC,h⟩ := Local.asymptotic
  refine ⟨M,C,hM,hC,?_⟩
  intro T _ _ P m hr hs hm hd
  obtain ⟨L,hL,_⟩ := main P hr hs
  exact ⟨L,hL,Quant.dihedral_lt P hr hs hL,h P m hm hd L (geometry_equations P hL)⟩

end CFMPA
