import Lean_Code.Foundations.Winding.Bipolar

/-! R2. Cancel the two occurrences of every edge on the complete sphere,
leaving the oriented triangle bounding its punctured disk. -/
namespace CFMP7.Winding.Radii
open Ball
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {F : Finset (Tri V)} {o : Tri V}

def Tri.rev (t : Tri V) : Tri V := ⟨t.a,t.c,t.b⟩

def Tri.dart (t : Tri V) (i : Fin 3) : V × V :=
  ![(t.a,t.b),(t.b,t.c),(t.c,t.a)] i

theorem Tri.sumDarts {G : Type} [AddCommGroup G] (t : Tri V) (w : V → V → G) :
    t.sumEdges w = ∑ i, w (t.dart i).1 (t.dart i).2 := by
  simp [Tri.sumEdges,Tri.dart,Fin.sum_univ_succ,add_assoc]

abbrev Mark (V : Type) := Tri V × Fin 3

def opposite (u v : Mark V) :=
  v.1.dart v.2 = Prod.swap (u.1.dart u.2)

def marks (F : Finset (Tri V)) := F ×ˢ (Finset.univ : Finset (Fin 3))

def Paired (F : Finset (Tri V)) :=
  ∀ u ∈ marks F, ∃! v, v ∈ marks F ∧ v ≠ u ∧ opposite u v

theorem Paired.cancel (h : Paired F) {G : Type} [AddCommGroup G] (w : V → V → G)
    (hs : ∀ i j, w j i = -w i j) :
    ∑ t ∈ F, t.sumEdges w = 0 := by
  let f (u : Mark V) := w (u.1.dart u.2).1 (u.1.dart u.2).2
  have hz : ∑ u ∈ marks F, f u = 0 := by
    refine Finset.sum_involution (fun u hu => (h u hu).choose) ?_
      (fun u hu _ => (h u hu).choose_spec.1.2.1)
      (fun u hu => (h u hu).choose_spec.1.1) ?_
    · intro u hu
      have hh := (h u hu).choose_spec.1.2.2
      unfold opposite at hh
      unfold f
      rw [hh]
      simp only [Prod.fst_swap,Prod.snd_swap]
      rw [hs,neg_add_cancel]
    intro u hu
    have hh := (h u hu).choose_spec.1.2.2
    unfold opposite at hh
    exact ((h _ (h u hu).choose_spec.1.1).choose_spec.2 u
      ⟨hu,(h u hu).choose_spec.1.2.1.symm,by unfold opposite; rw [hh]; simp⟩).symm
  unfold marks at hz
  rw [Finset.sum_product] at hz
  simpa only [Tri.sumDarts] using hz

theorem Paired.boundary (h : Paired (insert o.rev F)) (hne : o.rev ∉ F) : Boundary F o := by
  intro G _ w hs
  have he := h.cancel w hs
  rw [Finset.sum_insert hne] at he
  have hrev : o.rev.sumEdges w = -o.sumEdges w := by
    simp only [Tri.sumEdges,Tri.rev]
    rw [hs o.c o.a,hs o.b o.c,hs o.a o.b]
    abel
  rw [hrev] at he
  exact (neg_add_eq_zero.mp he).symm

/-- A purely discrete certificate for a boundary sphere with one marked
outer triangle. No quantified cochains or Euler inequalities occur here. -/
structure SphereOrder (D : Ball.Complex V) where
  faces : Finset (Tri V)
  interior : Finset V
  outer : Tri V
  order : Bipolar faces interior
  links : OrderedLinks faces interior
  lower : LowerConnected faces (rim D) order.rank
  paired : Paired (insert outer.rev faces)
  omitOuter : outer.rev ∉ faces
  full : ∀ x, ∃ y z, Wedge faces x y z
  label : ∀ x y z, Facet D x y z → Wedge faces x y z ∨ outer.wedge x z y

variable [Fintype V]

def SphereOrder.disk (s : SphereOrder D) : DiskData D where
  faces := s.faces
  interior := s.interior
  outer := s.outer
  counts := s.order.counts
  links := s.links
  graph := s.lower.graph
  boundary := s.paired.boundary s.omitOuter
  full := s.full
  label := s.label

theorem SphereOrder.mesh (s : SphereOrder D) (h : Qualified D) : ∃ p, Mesh D p :=
  s.disk.mesh h

def SphereOrdering := ∀ (V : Type) [Fintype V] (D : Ball.Complex V),
  Qualified D → Nonempty (SphereOrder D)

theorem euclideanPacking_of_order (h : SphereOrdering) : EuclideanPacking :=
  euclideanPacking_of_disks (fun V _ D hd => (h V D hd).map SphereOrder.disk)

end
end CFMP7.Winding.Radii
