import Lean_Code.Foundations.Winding.PlanarPerturb

/-! R2. Reduce Euclidean packing to an entirely combinatorial disk
certificate on the marked oriented boundary, without any radii, lengths,
positions or realizability fields. -/
namespace CFMP7.Winding.Radii
open Ball PlaneCircle
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V}

structure DiskData (D : Ball.Complex V) where
  faces : Finset (Tri V)
  interior : Finset V
  outer : Tri V
  counts : Counts faces interior
  links : OrderedLinks faces interior
  graph : DiskGraph faces (rim D)
  boundary : Boundary faces outer
  full : ∀ x, ∃ y z, Wedge faces x y z
  label : ∀ x y z, Facet D x y z → Wedge faces x y z ∨ outer.wedge x z y

theorem plane_cycle {a b c d : PlaneCircle} (h : PlaneFace a b c d) : PlaneFace b c a d := by
  unfold PlaneFace at *
  rw [area_cycle a b c] at h
  tauto

theorem FlatDisk.faces {F : Finset (Tri V)} {o : Tri V} {p : V → PlaneCircle}
    (h : FlatDisk F o p) {x y z : V} (hf : Wedge F x y z ∨ o.wedge x z y) (w : V) :
    PlaneFace (p x) (p y) (p z) (p w) := by
  rcases hf with hw|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h.bounded_face hw w
  · exact h.outer_face w
  · exact plane_cycle (plane_cycle (h.outer_face w))
  exact plane_cycle (h.outer_face w)

theorem DiskData.plane [Fintype V] (d : DiskData D) : ∃ p, PlanePacking D p := by
  obtain ⟨p,_,ht,hp⟩ := d.counts.centers d.links d.graph
  have hf : FlatDisk d.faces d.outer p :=
    ⟨d.boundary,fun t hm => hp _ _ _ ⟨t,hm,Or.inl ⟨rfl,rfl,rfl⟩⟩,d.full⟩
  have hh : Contacts d.faces p := fun i j k hw => ht i j (d.graph.edge i j k hw)
  exact ⟨p,hf.separate hh,ht,fun x y z h w _ _ _ => hf.faces (d.label x y z h) w⟩

theorem DiskData.mesh [Fintype V] (d : DiskData D) (h : Qualified D) : ∃ p, Mesh D p := by
  obtain ⟨_,hp⟩ := d.plane
  exact hp.frame.mesh h

def DiskExistence := ∀ (V : Type) [Fintype V] (D : Ball.Complex V),
  Qualified D → Nonempty (DiskData D)

theorem euclideanPacking_of_disks (h : DiskExistence) : EuclideanPacking := by
  apply euclideanPacking_of_plane
  intro V _ D hd
  obtain ⟨d⟩ := h V D hd
  exact d.plane

end
end CFMP7.Winding.Radii
