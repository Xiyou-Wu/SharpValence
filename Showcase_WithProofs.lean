import Showcase
import Lean_Code

/-! # Proofs of the two showcase statements -/

namespace SharpValence
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Review
open scoped Classical

/-- Existence and uniqueness, expressed in the measured interface. -/
theorem main : MainStatement := by
  intro T _ _ P h d
  obtain ⟨L,g,u⟩ := CFMPA.main P h d
  exact ⟨L, (measured_iff P L).mpr g, fun K p t => u K ⟨p,t⟩⟩

/-- Sharpness, using the explicit 175-tetrahedron construction. -/
theorem sharp : Sharpness := CFMPA.Sharp.sharp_expanded

end SharpValence

#print axioms SharpValence.main
#print axioms SharpValence.sharp
