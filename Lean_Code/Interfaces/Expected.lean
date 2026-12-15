import Lean_Code.Interfaces.Input
import Lean_Code.Foundations.Shared.Spec

/-! Independent target extracted from R2 lines 54, 64–66, 212–219, 301–305,
1820–1839. This file imports neither the implementation of existence nor
any of its target aliases. The extended equations in the uniqueness clause
are stronger than comparing only two ordinary realizations (R2 Prop. 2.1). -/
noncomputable section
namespace CFMPA.Review
open CFMP7 CFMP7.Spec CFMP7.Realization
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)

/-- All quantities refer to the identical vertex labelling and length assignment. -/
def Measured (L : Spec.Edge P → ℝ) : Prop :=
  (∀ e, 0 < L e) ∧
  ∃ h : ∀ e, 1 < Real.cosh (L e),
    let G := gramOf (edgeMap P) (fun e => Real.cosh (L e)) h
    let p := gramOf_compatible (edgeMap P) (fun e => Real.cosh (L e)) h
    (∀ t, Ordinary (G t)) ∧
    (∀ t i j, i ≠ j → distCosh (G t) (corner (G t) i j) (corner (G t) j i) =
      Real.cosh (L (read P (t, Glue.index i j)))) ∧
    (∀ s, dihedral P (fun e => Real.cosh (L e)) s ∈ Set.Ioo 0 Real.pi) ∧
    (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
       dihedral P (fun e => Real.cosh (L e)) s = 2 * Real.pi) ∧
    (∀ t, IsCompact {x | Block (G t) x}) ∧
    (∀ t i (x y : Face (G t) i),
      distCosh (G (P.mate t i)) ((p t i).faceEquiv x).val ((p t i).faceEquiv y).val =
        distCosh (G t) x.val y.val) ∧
    (∃ h : Glued p ≃ₜ Kernel.FixedCore P, ∀ x : Pieces G,
      h (Quot.mk (Seam p) x) = Quot.mk (Seam (Kernel.standard_compatible P))
        (Kernel.overall G (fun _ => Kernel.standard) x)) ∧
    (∃ m : MetricSpace (Glued p), metricTopology m = (inferInstance : TopologicalSpace (Glued p)) ∧
      LocalPieces p m ∧ (letI := m
                         CompleteSpace (Glued p) ∧ FiniteVolume (Glued p) ∧
                         ∀ x, LocalChart (boundary p) x))

theorem measured_iff (L : Spec.Edge P → ℝ) : Measured P L ↔
    (∀ e, 0 < L e) ∧ ∃ h : Closed P (Real.cosh ∘ L),
      let p := gramOf_compatible (edgeMap P) _ h.pos
      Marked p ∧ Atlas p := by
  constructor
  · rintro ⟨hl,h,ho,_,ha,ht,hc,hf,hm,hg⟩
    exact ⟨hl,⟨h,ho,ha,ht⟩,⟨hc,hf,hm⟩,hg⟩
  · rintro ⟨hl,h,⟨hc,hf,hm⟩,hg⟩
    exact ⟨hl,h.pos,h.ordinary,
      fun t _ _ ne => common_length (edgeMap P) (Real.cosh ∘ L) h.pos t ne,
      h.angles,h.turns,hc,hf,hm,hg⟩

def Expected : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (P : Pairing T),
    (∀ t j k, j ≠ k → ¬ Relation.EqvGen (Cross P) (t,j,k) (t,k,j)) →
    (∀ e, 7 ≤ (Finset.univ.filter (fun s => read P s = e)).card) →
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      ∀ L' : Spec.Edge P → ℝ, (∀ e, 0 < L' e) →
        (∀ e, ∑ s ∈ Finset.univ.filter (fun s => read P s = e),
          dihedral P (fun a => Real.cosh (L' a)) s = 2 * Real.pi) → L' = L

/-- A proof of the strengthened target really gives a unique measured geometry. -/
theorem expected_implies_unique_geometry (h : Expected) [Nonempty T]
    (hcyc : NoReturn P) (hd : Seven P) : ∃! L, Measured P L := by
  obtain ⟨l,hl,unique⟩ := h T P hcyc hd
  refine ⟨l,hl,fun l' hl' => ?_⟩
  obtain ⟨hp,hc,_⟩ := (measured_iff P l').mp hl'
  exact unique l' hp hc.turns

end CFMPA.Review

#print axioms CFMPA.Review.measured_iff
#print axioms CFMPA.Review.expected_implies_unique_geometry
