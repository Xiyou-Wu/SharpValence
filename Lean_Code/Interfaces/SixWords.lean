import Lean_Code.Interfaces.VerifiedWords
import Lean_Code.Interfaces.MeasureChart
import Lean_Code.Proofs.Family.Homeo

/-! R2 §12, six-letter example. Independent checks use the literal
word tables, the entire marked spaces and their actual Borel masses. -/
noncomputable section
namespace CFMPA.Review.Words
open CFMPA CFMPA.Family CFMPA.Kojima CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Oct CFMP7.Kernel
open scoped Classical

def first : Word 6 := fun i => ![false,false,true,false,true,true] i
def second : Word 6 := fun i => ![false,false,true,true,false,true] i

theorem six_literal :
    (∀ i, second (1-i) = first i) ∧ (¬ ∃ j, ∀ i, second (i+j) = first i) ∧
      weight first = 3 ∧ weight second = 3 := by decide +kernel

theorem six_spaces :
    ∃ (M : WordSpace first) (N : WordSpace second),
      CompactSpace M.Space ∧ CompactSpace N.Space ∧
      ConnectedSpace M.Space ∧ ConnectedSpace N.Space ∧
      ConnectedSpace ↥M.bd ∧ ConnectedSpace ↥N.bd ∧
      CompleteSpace M.Space ∧ CompleteSpace N.Space ∧
      (∀ x, LocalChart M.bd x) ∧ (∀ x, LocalChart N.bd x) ∧
      physical (pairing first) M.L = V 6 3 ∧ physical (pairing second) N.L = V 6 3 ∧
      Volume.markedMeasure M.c Set.univ = ENNReal.ofReal (V 6 3) ∧
      Volume.markedMeasure N.c Set.univ = ENNReal.ofReal (V 6 3) ∧
      ¬ Nonempty (M.Space ≃ₜ N.Space) := by
  obtain ⟨M,cm,_,hm⟩ := geometric_word first (by decide)
  obtain ⟨N,cn,_,hn⟩ := geometric_word second (by decide)
  obtain ⟨v,u,diff⟩ := b_six M N
  refine ⟨M,N,space_compact M,space_compact N,space_connected M,space_connected N,
    boundary_connected M,boundary_connected N,cm,cn,hm,hn,v,u,?_,?_,diff⟩
  · rw [←v]; exact Volume.total_mass M.geo M.geo.2.1
  rw [←u]; exact Volume.total_mass N.geo N.geo.2.1

theorem six_cores :
    ¬ Nonempty (FixedCore (pairing first) ≃ₜ FixedCore (pairing second)) := by
  obtain ⟨M,N,_,_,_,_,_,_,_,_,_,_,_,_,_,_,diff⟩ := six_spaces
  rintro ⟨f⟩
  exact diff ⟨(M.identify.trans (fixedCoreHomeomorph M.c)).trans
    (f.trans (N.identify.trans (fixedCoreHomeomorph N.c)).symm)⟩

end CFMPA.Review.Words
#print axioms CFMPA.Review.Words.six_literal
#print axioms CFMPA.Review.Words.six_spaces
#print axioms CFMPA.Review.Words.six_cores
