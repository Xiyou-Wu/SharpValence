import Lean_Code.Proofs.Sharp.Slice

/-! Side pairing on the actual finite fibers of a geodesic triangulation.
The same hyperbolic triangle can contribute several points. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X Y F : Type} {p : Plane → Y} {t : F → Triangle}
    {f : X → Y} {label : X → F} {β : F → Plane → X}

abbrev SheetAt (t : F → Triangle) (p : Plane → Y) (y : Y) :=
  Σ i, ↥(fiber p (t i).points y)

def vertexImages (p : Plane → Y) (a : SideAtlas t β) :=
  range (fun j => p (a.edge j 0)) ∪ range (fun j => p (a.edge j 1))

theorem regular_off_vertices (a : SideAtlas t β) {y : Y} (hy : RegularValue p t y) :
    y ∉ vertexImages p a := by
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact hy j.1 ⟨_,(a.sides _ _).mpr ⟨j.2,0,rfl⟩,rfl⟩
  · exact hy j.1 ⟨_,(a.sides _ _).mpr ⟨j.2,1,rfl⟩,rfl⟩

def Incidence (p : Plane → Y) (a : SideAtlas t β) (y : Y) :=
  {z : Dart F × I // p (a.edge z.1 z.2) = y}

variable (h : FaceCharts p t f label β) (a : SideAtlas t β) {y : Y}

def atInc (z : Incidence p a y) : SheetAt t p y :=
  ⟨z.val.1.1,a.edge z.val.1 z.val.2,
    (t _).compact.isClosed.frontier_subset
      ((a.sides _ _).mpr ⟨z.val.1.2,z.val.2,rfl⟩),z.property⟩

theorem atInc_onto (s : SheetAt t p y) (hs : s.2.val ∈ frontier (t s.1).points) :
    ∃ z : Incidence p a y, atInc a z = s := by
  obtain ⟨i,⟨x,hx,he⟩⟩ := s
  obtain ⟨k,u,e⟩ := (a.sides i x).mp hs
  subst x
  exact ⟨⟨⟨(i,k),u⟩,he⟩,rfl⟩

theorem atInc_inj (hy : y ∉ vertexImages p a) :
    Function.Injective (atInc a (p := p) (y := y)) := by
  rintro ⟨⟨⟨i,k⟩,u⟩,hu⟩ ⟨⟨⟨j,l⟩,v⟩,hv⟩ h
  have H := congrArg (fun s : SheetAt t p y => (s.1,s.2.val)) h
  change (i,a.edge (i,k) u) = (j,a.edge (j,l) v) at H
  obtain ⟨rfl,H⟩ := Prod.mk.inj H
  have h0 : u ≠ 0 := by
    intro e
    subst u
    exact hy (.inl ⟨_,hu⟩)
  have h1 : u ≠ 1 := by
    intro e
    subst u
    exact hy (.inr ⟨_,hu⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a.unique i k u h0 h1 l v H.symm)
  rfl

include h in
theorem inc_opposite (j : Dart F) (u : I) :
    p (a.edge (a.mate j) u) = p (a.edge j u) := by
  have he (k : Dart F) : a.edge k u ∈ (t k.1).points :=
    (t _).compact.isClosed.frontier_subset ((a.sides _ _).mpr ⟨k.2,u,rfl⟩)
  rw [← h.lift _ _ (he (a.mate j)),← h.lift _ _ (he j),a.glue]

def incSwap (h : FaceCharts p t f label β) (a : SideAtlas t β) (y : Y) :
    Equiv.Perm (Incidence p a y) :=
  let m (z : Incidence p a y) : Incidence p a y :=
    ⟨(a.mate z.val.1,z.val.2),(inc_opposite h a _ _).trans z.property⟩
  have hm : Function.Involutive m := by
    intro z
    apply Subtype.ext
    exact Prod.ext (a.invol _) rfl
  ⟨m,m,hm,hm⟩

end CFMPA.Sharp
