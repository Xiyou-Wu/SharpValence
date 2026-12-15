import Lean_Code.MainTheorem

/-! Uniqueness excludes a geometric realization if an extended solution is flat. -/
namespace CFMPA.Sharp
open CFMP7 CFMP7.Realization CFMP7.Spec
variable {T : Type} [Fintype T] (P : Pairing T)

theorem flat_obstruction (K : Edge P → ℝ)
    (hk : Equations P K)
    (hf : ∃ s, dihedral P (Real.cosh ∘ K) s ∉ Set.Ioo 0 Real.pi) :
    ¬ ∃ L, Geometry P L := by
  rintro ⟨L,hL⟩
  obtain rfl := Global.geometry_unique local_strict hL hk
  obtain ⟨_,h,_⟩ := hL
  obtain ⟨s,hf⟩ := hf
  exact hf (h.angles s)

end CFMPA.Sharp
