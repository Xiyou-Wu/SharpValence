import Lean_Code.Proofs.Family.Genus
import Lean_Code.Proofs.Family.Orientation
import Lean_Code.Proofs.Local.General
import Lean_Code.Proofs.Local.Canonical
import Lean_Code.Proofs.Minimality
import Lean_Code.Proofs.Distribution

/-! Independent type checks for §11–12 and Theorem 1.5. -/
noncomputable section
namespace CFMPA.Review.Words
open CFMPA CFMPA.Family CFMPA.Kojima CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Oct CFMP7.Kernel
open scoped Classical

/-- Literal ordered faces of the manuscript table, including left and right labels. -/
def manuscript : Bool → Fin 12 → Fin 3 × (Fin 3 → Fin 4)
  | false => ![(0,![0,1,3]),(2,![1,3,2]),(0,![0,1,2]),(2,![0,3,2]),
    (1,![0,1,3]),(2,![1,0,3]),(1,![0,1,2]),(2,![0,2,1]),
    (1,![1,3,2]),(1,![2,0,3]),(0,![1,2,3]),(0,![0,2,3])]
  | true => ![(0,![0,1,3]),(1,![1,3,2]),(0,![0,1,2]),(2,![1,2,3]),
    (1,![0,2,3]),(2,![0,3,2]),(1,![0,1,3]),(1,![1,2,0]),
    (0,![2,3,0]),(2,![2,1,0]),(0,![1,2,3]),(2,![0,3,1])]

theorem literal : ∀ a k i, tet a k = (manuscript a k).1 ∧
    Family.vertex a k i = (manuscript a k).2 i := by decide

variable {n m : ℕ} [NeZero n] [NeZero m] {w v : Word n}

theorem manifold (w : Word n) (hn : 2 ≤ n) :
    ∃ M : WordSpace w, CompactSpace M.Space ∧ ConnectedSpace M.Space ∧
      CompleteSpace M.Space ∧ (∀ x, LocalChart M.bd x) ∧ Orientable (pairing w) ∧
      ConnectedSpace ↥M.bd ∧ Nat.card (Descent.Germ.Class ↥M.bd) = 2^(2*(3*n-1)) ∧
      genus ↥M.bd = 3*n-1 ∧ Kojima.Canonical (pairing w) M.L ∧
      physical (pairing w) M.L = V n (weight w) ∧
      (3*(n:ℝ)-1)*v8 < physical (pairing w) M.L ∧ physical (pairing w) M.L < 3*(n:ℝ)*v8 := by
  obtain ⟨M,hc,_,ch⟩ := geometric_word w hn
  refine ⟨M,space_compact M,space_connected M,hc,ch,orientable w,boundary_connected M,
    boundary_count M,boundary_genus M,Kojima.word w hn M.geo,family_volume w M.geo,?_⟩
  rw [family_volume w M.geo]
  exact V_window hn (weight_le w)

theorem minimal (w : Word n) (hn : 2 ≤ n) (U : Type) [Fintype U] (Q : Pairing U)
    (e : FixedCore Q ≃ₜ FixedCore (pairing w))
    (h : ∀ x, e x ∈ boundary (standard_compatible (pairing w)) ↔ x ∈ boundary (standard_compatible Q)) :
    3*n ≤ Fintype.card U := by
  rw [← Complexity.word_minimal w hn]
  exact Nat.sInf_le (show Fintype.card U ∈ Complexity.sizes (pairing w) from ⟨U,_,Q,⟨e,h⟩,rfl⟩)

theorem classification (hn : 2 ≤ n) (M : WordSpace w) (N : WordSpace v) :
    (Nonempty (M.Space ≃ₜ N.Space) ↔ ∃ k : ZMod n, ∀ i, v (i+k) = w i) ∧
    (Nonempty (M.Space ≃ᵢ N.Space) ↔ ∃ k : ZMod n, ∀ i, v (i+k) = w i) ∧
    Nonempty ((M.Space ≃ᵢ M.Space) ≃*
      Multiplicative ↥(AddAction.stabilizer (ZMod n) (⟨w,rfl⟩ : Weighted n (weight w)))) :=
  ⟨M.homeomorphic_iff N hn,M.isometry_iff N hn,⟨WordSpace.isometryGroup hn ⟨w,rfl⟩ M⟩⟩

theorem size (hn : 2 ≤ n) (hm : 2 ≤ m) {u : Word m} (M : WordSpace w) (N : WordSpace u)
    (f : M.Space ≃ₜ N.Space) : n = m := M.homeo_size N hn hm f

theorem shapes (M : WordSpace w) (N : WordSpace v) (hw : weight w = weight v) :
    ∃ τ : Equiv.Perm (Tet n), ∀ t, M.A t = N.A (τ t) := same_shapes hw M.geo N.geo M.h N.h

theorem count (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    (Nat.card (Quotient (homeSetoid (V n j))) : ℝ) = 1/(n:ℝ) *
      ∑ d ∈ (n.gcd j).divisors, (d.totient : ℝ) * (n/d).choose (j/d) := b_formula hn hj
end CFMPA.Review.Words
#print axioms CFMPA.Review.Words.literal
#print axioms CFMPA.Review.Words.manifold
#print axioms CFMPA.Review.Words.minimal
#print axioms CFMPA.Review.Words.classification
#print axioms CFMPA.Review.Words.size
#print axioms CFMPA.Review.Words.shapes
#print axioms CFMPA.Review.Words.count
#print axioms CFMPA.Kojima.WordSpace.rigid
#print axioms CFMPA.Family.V_spacing
#print axioms CFMPA.Family.V_asymptotic
#print axioms CFMPA.Family.Oriented.action
#print axioms CFMPA.Family.Two.ex_main
#print axioms CFMPA.Family.b_order_formula
#print axioms CFMPA.Kojima.nine
#print axioms CFMPA.Kojima.two
