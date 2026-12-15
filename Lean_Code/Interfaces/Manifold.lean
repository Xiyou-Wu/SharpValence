import Lean_Code.Interfaces.BranchLift
import Lean_Code.Proofs.Cover.Section

/-! R2 Theorem 1.1. The input is now the topological manifold condition.
A local Euclidean chart need only be known at each edge midpoint. There
is no assumption on orientation or compatibility of charts. -/
noncomputable section
namespace CFMPA.Review.Branch
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Topology Equiv Set
open CFMPA.Cover CFMPA.Review.Germs
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)

def MidpointCharts : Prop := ∀ e : Spec.Edge P,
  CFMPA.Sharp.LocalHalfSpace (Spec.boundary (standard_compatible P)) (centerOf P e)

theorem sections (chart : MidpointCharts P) (e : Spec.Edge P) :
    ∃ s, AtCenter P s (centerOf P e) := by
  letI : T2Space (FixedCore P) := glued_t2 _
  letI : T2Space (FixedCore (Q P)) := glued_t2 _
  obtain ⟨U,op,hx,_,s,hs,h⟩ := punctured_section (erase_surj P) (cover P)
    (centers_finite P) ⟨e,rfl⟩ (chart e) (center_interior P e)
  exact ⟨s,U,op,hx,hs,h⟩

theorem signs (chart : MidpointCharts P) :
    ∃ ε : Spec.SlotAt T → ℤˣ, ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
      ε (P.mate t i, Glue.index (P.label t i j) (P.label t i k)) * Perm.sign (P.label t i) =
        -ε (t,Glue.index j k) := by
  choose s hs using sections P chart
  have H (u : Spec.SlotAt T) : ∃ z, Sign P (s (Spec.read P u)) u.1 (middle u.2) z :=
    pick P _ _ _ (mid_block ((by decide : ∀ q : Fin 6,
      (Slot.endpoints q).1 ≠ (Slot.endpoints q).2) u.2))
      ⟨Spec.read P u,rfl⟩ (hs (Spec.read P u))
  choose ε sig using H
  refine ⟨ε,fun t i j k ji ki jk => ?_⟩
  have edgeEq : Spec.read P (P.mate t i, Glue.index (P.label t i j) (P.label t i k)) =
      Spec.read P (t,Glue.index j k) :=
    (Quot.sound (Spec.Across.face (P := P) t i j k ji ki jk)).symm
  have h₁ := sig (t,Glue.index j k)
  have h₂ := sig (P.mate t i, Glue.index (P.label t i j) (P.label t i k))
  dsimp only at h₁ h₂
  rw [middle_index jk] at h₁
  rw [edgeEq,middle_index ((P.label t i).injective.ne jk),← mid_across (P.label t i) ji ki] at h₂
  exact agree P _ t i (mid_block jk) (fun l => (mid_bounds jk l).2) (mid_zero ji ki) h₁ h₂

theorem noFlip (chart : MidpointCharts P) : NoFlip P := by
  obtain ⟨ε,sign⟩ := signs P chart
  let c : Spec.Edge (Q P) → ℤˣ :=
    Quot.lift (fun u => u.1.2 * (ε (down u))⁻¹) (by
      rintro _ _ ⟨⟨t,z⟩,i,j,k,ji,ki,jk⟩
      change z * (ε (t,Glue.index j k))⁻¹ = -z * (Perm.sign (P.label t i))⁻¹ *
        (ε (P.mate t i, Glue.index (P.label t i j) (P.label t i k)))⁻¹
      rw [mul_assoc, ← mul_inv_rev, sign t i j k ji ki jk]
      simp)
  intro u hu
  have H : u.1.2 * (ε (down u))⁻¹ = -u.1.2 * (ε (down u))⁻¹ := congrArg c hu
  exact Int.units_ne_iff_eq_neg.mpr (mul_right_cancel H) rfl

theorem noReturn (chart : MidpointCharts P) : NoReturn P :=
  (noReturn_iff_coherent P).mpr ((Cover.noFlip_iff_coherent P).mp (noFlip P chart))

end CFMPA.Review.Branch

namespace CFMPA.Review
open CFMP7 CFMP7.Realization CFMP7.Kernel Topology
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)

theorem noReturn_of_manifold
    (chart : ∀ x, CFMPA.Sharp.LocalHalfSpace (Spec.boundary (standard_compatible P)) x) :
    NoReturn P := Branch.noReturn P (fun _ => chart _)

theorem manifold_main [Nonempty T]
    (chart : ∀ x, CFMPA.Sharp.LocalHalfSpace (Spec.boundary (standard_compatible P)) x)
    (d : ∀ e, 7 ≤ (Finset.univ.filter (fun s => Spec.read P s = e)).card) :
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      ∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => Spec.read P s = e),
          Spec.dihedral P (fun a => Real.cosh (K a)) s = 2*Real.pi) → K = L := by
  obtain ⟨L,geom,h⟩ := CFMPA.main P (noReturn_of_manifold P chart) d
  exact ⟨L,(measured_iff P L).mpr geom,fun K hp hs => h K ⟨hp,hs⟩⟩

end CFMPA.Review
#print axioms CFMPA.Review.Branch.noReturn
#print axioms CFMPA.Review.manifold_main
