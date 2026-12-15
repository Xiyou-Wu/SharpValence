import Lean_Code.Foundations.Winding.SurfaceLinks

/-! R2. Assemble a marked packing from a regular oriented sphere with
a suitable vertex order. All faces here are computed from the input. -/
namespace CFMP7.Winding.Radii
open Ball
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {o : Tri V}

theorem sphereOrder_of_marked (h : Qualified D) (hr : RegularRim D) (hf : FanConnected D)
    (ho : o ∈ surface D) (b : Bipolar (punctured D o) (free o))
    (hl : LowerConnected (punctured D o) (rim D) b.rank) : Nonempty (SphereOrder D) := by
  obtain ⟨L⟩ := ordered_surface h hr hf ho
  refine ⟨⟨punctured D o,free o,o.rev,b,L,hl,?_,?_,puncture_full h o ho,puncture_label o⟩⟩
  · change Paired (insert o ((surface D).erase o))
    rw [Finset.insert_erase ho]
    exact surface_paired h hr
  change o ∉ (surface D).erase o
  simp

theorem marked_mesh (h : Qualified D) (hr : RegularRim D) (hf : FanConnected D)
    (ho : o ∈ surface D) (b : Bipolar (punctured D o) (free o))
    (hl : LowerConnected (punctured D o) (rim D) b.rank) : ∃ p, Mesh D p := by
  obtain ⟨s⟩ := sphereOrder_of_marked h hr hf ho b hl
  exact s.mesh h

end
end CFMP7.Winding.Radii
