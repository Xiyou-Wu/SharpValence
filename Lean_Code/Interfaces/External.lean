import Lean_Code.Interfaces.LocalOrientation
import Lean_Code.Interfaces.Expected
import Lean_Code.MainTheorem

/-! R2 lines 54, 64–66, 212–214, 301–305. Transport from an external
marked topological space. Orientations are allowed to vary independently
on interior neighbourhoods. -/
noncomputable section
namespace CFMPA.Review.Germs
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Set Topology
open scoped Classical
variable {T : Type} (P : Pairing T)

theorem center_interior (e : Spec.Edge P) :
    centerOf P e ∉ Spec.boundary (standard_compatible P) := by
  obtain ⟨⟨t,s⟩,rfl⟩ := Spec.onto P e
  change Spec.point (standard_compatible P) t (asPiece (middle s)) ∉ _
  rw [point_boundary]
  rintro ⟨i,hi⟩
  have ne := (by decide : ∀ q : Fin 6, (Slot.endpoints q).1 ≠ (Slot.endpoints q).2) s
  rw [asPiece_val (show Block standard (middle s).val from mid_block ne),
    standard_row,(middle s).property] at hi
  have hu : (middle s).val i < 2/3 := (mid_bounds ne i).2
  linarith

variable {X : Type} [TopologicalSpace X]

def LocalAtInterior (bd : Set X) : Prop :=
  ∀ x : X, x ∉ bd → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (Orientation U)

def InteriorCharts (bd : Set X) : Prop :=
  ∀ x : X, x ∉ bd → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ f : U → (Fin 3 → ℝ), IsOpenEmbedding f

theorem of_euclidean_orientation (o : Orientation (Fin 3 → ℝ)) {bd : Set X}
    (charts : InteriorCharts bd) : LocalAtInterior bd := by
  intro x hx
  obtain ⟨U,op,mem,f,hf⟩ := charts x hx
  exact ⟨U,op,mem,⟨o.pull hf⟩⟩

theorem local_of_marking (h : FixedCore P ≃ₜ X) {bd : Set X}
    (mark : ∀ x, h x ∈ bd ↔ x ∈ Spec.boundary (standard_compatible P))
    (localO : LocalAtInterior bd) : LocalOrientability P := by
  intro e
  obtain ⟨U,op,mem,⟨o⟩⟩ := localO (h (centerOf P e))
    (fun hx => center_interior P e ((mark _).mp hx))
  refine ⟨h.symm '' U,h.symm.isOpenMap _ op,⟨_,mem,h.symm_apply_apply _⟩,
    ⟨o.pull (h.symm.image U).symm.isOpenEmbedding⟩⟩

variable [Fintype T] [Nonempty T] [T2Space X]
  {B : T → Realization.Gram} {cut : Compatible P B} {out : Pieces B → X}

theorem external_main (presentation : External.Presentation cut out)
    (localO : LocalAtInterior (External.rim out)) (d : Spec.Seven P) :
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      (∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Spec.slots P e, Spec.dihedral P (Real.cosh ∘ K) s = 2*Real.pi) → K = L) ∧
      ∃ h : Spec.Closed P (Real.cosh ∘ L),
        let G := gramOf (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
        let p := gramOf_compatible (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
        Spec.Atlas p ∧ ∃ f : Glued p ≃ₜ X,
          (∀ x : Pieces G, f (Quot.mk (Seam p) x) = out (overall G B x)) ∧
          ∀ x, f x ∈ External.rim out ↔ x ∈ Spec.boundary p := by
  have H := local_of_marking P (presentation.marked (standard_compatible P))
    (presentation.marked_boundary _) localO
  obtain ⟨L,geom,unique⟩ := CFMPA.main P (noReturn P H) d
  refine ⟨L,(measured_iff P L).mpr geom,fun K hp hs => unique K ⟨hp,hs⟩,?_⟩
  obtain ⟨_,h,_,atlas⟩ := geom
  exact ⟨h,atlas,presentation.marked _,presentation.marked_mk _,presentation.marked_boundary _⟩

end CFMPA.Review.Germs
#print axioms CFMPA.Review.Germs.center_interior
#print axioms CFMPA.Review.Germs.of_euclidean_orientation
#print axioms CFMPA.Review.Germs.external_main
