import Lean_Code.Foundations.Winding.ShellCounts
import Lean_Code.Foundations.Winding.Incident

/-! No supplied boundary order, embedding, or face counts are needed
for packing a qualified shellable ball. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V}

theorem disk_of_shell (hs : Shellable D) (hq : Qualified D) : Nonempty (DiskData D) := by
  have hr := regular_rim hq
  have hf := fan_of_shell hs hq hr
  obtain ⟨o,ho⟩ := surface_nonempty hs hq
  exact disk_of_counts hs hq hr ho
    (punctured_counts hs ho (incident_surface hq hf (rim_conn hs hq)))

theorem mesh_of_shell (hs : Shellable D) (hq : Qualified D) : ∃ p, Mesh D p := by
  obtain ⟨d⟩ := disk_of_shell hs hq
  exact d.mesh hq

theorem representative_of_shell (hs : Shellable D) (hq : Qualified D) :
    ∃ p, Representative D p := by
  obtain ⟨p,hp⟩ := mesh_of_shell hs hq
  exact ⟨p,hp.representative⟩

end CFMP7.Winding.Radii

