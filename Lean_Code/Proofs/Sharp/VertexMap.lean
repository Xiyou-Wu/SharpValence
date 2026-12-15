import Lean_Code.Proofs.Sharp.SurfaceMap
import Lean_Code.Proofs.Global.CornerOrder

/-! R2 Lemma 7.2. The corner orbits really are the vertices of the
source quotient. Projections may identify several corners of one face. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical
variable {X F : Type} {t : F → Triangle} {β : F → Plane → X}
    {a : SideAtlas t β} {η : F → ℝ} {o : OrientedSides a η}
    {next : Equiv.Perm (Dart F)}

def cutCorner (t : F → Triangle) (j : Dart F) : F × Plane :=
  (j.1,((t j.1).vertex j.2).val)

def sideAt (a : SideAtlas t β) (b : Dart F) (u : I) := (b.1,a.edge b u)

def SideStep (a : SideAtlas t β) (x y : F × Plane) : Prop :=
  ∃ (j : Dart F) (u : I), x = sideAt a j u ∧ y = sideAt a (a.mate j) u

theorem cut_inj (t : F → Triangle) : Function.Injective (cutCorner t) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (vertex_inj _ (Subtype.ext h))

theorem side_step_next (hn : o.Next next) (j : Dart F) :
    ∃ b, (o.sign b < 0 ∧ cutCorner t j = sideAt a b 0 ∧
        cutCorner t (next j) = sideAt a (a.mate b) 0) ∨
      (0 < o.sign b ∧ cutCorner t j = sideAt a b 1 ∧
        cutCorner t (next j) = sideAt a (a.mate b) 1) := by
  obtain ⟨b,hb,hb',H⟩ := hn j
  refine ⟨b,?_⟩
  rcases H with ⟨h,h1,h2⟩|⟨h,h1,h2⟩
  · exact .inl ⟨h,Prod.ext hb.symm (congrArg Subtype.val h1),
      Prod.ext hb'.symm (congrArg Subtype.val h2)⟩
  exact .inr ⟨h,Prod.ext hb.symm (congrArg Subtype.val h1),
    Prod.ext hb'.symm (congrArg Subtype.val h2)⟩

theorem sided_endpoint (hn : o.Next next) (j b : Dart F) (u : I)
    (h : cutCorner t j = sideAt a b u) : u = 0 ∨ u = 1 := by
  by_contra! hne
  obtain ⟨c,hc⟩ := side_step_next hn j
  have H (v) (he : cutCorner t j = sideAt a c v) : u = v := by
    obtain ⟨hb,he'⟩ := Prod.mk.inj (h.symm.trans he)
    have e : a.edge (b.1,c.2) v = a.edge (b.1,b.2) u :=
      (congrArg (fun i => a.edge (i,c.2) v) hb).trans he'.symm
    exact (Prod.mk.inj (a.unique b.1 b.2 u hne.1 hne.2 c.2 v e)).2.symm
  rcases hc with h0|h1
  · exact hne.1 (H 0 h0.2.1)
  exact hne.2 (H 1 h1.2.1)

variable [Fintype F]

theorem side_traversal (hn : o.Next next) (b : Dart F) (u : I) (hu : u = 0 ∨ u = 1) :
    ∃ j k, cutCorner t j = sideAt a b u ∧ cutCorner t k = sideAt a (a.mate b) u ∧
      sourceVertex next j = sourceVertex next k := by
  choose edge he using side_step_next hn
  have hi : Function.Injective edge := by
    intro i j h
    apply cut_inj t
    have H := he i
    rw [h] at H
    rcases H with x|x <;> rcases he j with y|y
    · exact x.2.1.trans y.2.1.symm
    · exact (x.1.not_ge y.1.le).elim
    · exact (y.1.not_ge x.1.le).elim
    exact x.2.1.trans y.2.1.symm
  have hs := Finite.surjective_of_injective hi
  obtain ⟨j,hj⟩ := hs b
  obtain ⟨k,hk⟩ := hs (a.mate b)
  have H := he j
  have H' := he k
  rw [hj] at H
  rw [hk,o.reverse,a.invol b] at H'
  rcases hu with rfl|rfl <;> rcases H with x|x <;> rcases H' with y|y
  · linarith [x.1,y.1]
  · exact ⟨j,next j,x.2.1,x.2.2,(vertex_step next j).symm⟩
  · exact ⟨next k,k,y.2.2,y.2.1,vertex_step next k⟩
  · linarith [x.1,y.1]
  · linarith [x.1,y.1]
  · exact ⟨next k,k,y.2.2,y.2.1,vertex_step next k⟩
  · exact ⟨j,next j,x.2.1,x.2.2,(vertex_step next j).symm⟩
  linarith [x.1,y.1]

end CFMPA.Sharp
