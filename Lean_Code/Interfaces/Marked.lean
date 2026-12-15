import Lean_Code.Interfaces.Manifold

/-! R2 Theorem 1.1 with the manifold given externally. The marking
commutes blockwise, agrees on the truncation boundary, and the argument
uses only topological charts on the given external space. -/
noncomputable section
namespace CFMPA.Review
open CFMP7 CFMP7.Realization CFMP7.Kernel Topology
open scoped Classical
variable {T : Type} [Fintype T] (P : Pairing T)
  {X : Type} [TopologicalSpace X]

theorem chart_pull {Y : Type} [TopologicalSpace Y] {U : Set X} {V : Set Y}
    (h : X ≃ₜ Y) (mark : ∀ x, h x ∈ V ↔ x ∈ U) (x : X)
    (chart : CFMPA.Sharp.LocalHalfSpace V (h x)) :
    CFMPA.Sharp.LocalHalfSpace U x := by
  unfold CFMPA.Sharp.LocalHalfSpace at chart
  rw [propext (mark x)] at chart
  obtain ⟨W,r,op,hx,hr,e,h0,hb⟩ := chart
  let Z := h.symm '' W
  let g : Z ≃ₜ W := (h.symm.image W).symm
  have gval (z : Z) : (g z).val = h z.val := rfl
  have mem : x ∈ Z := ⟨h x,hx,h.symm_apply_apply _⟩
  refine ⟨Z,r,h.symm.isOpenMap _ op,mem,hr,g.trans e,?_,?_⟩
  · have eq : g ⟨x,mem⟩ = ⟨h x,hx⟩ := Subtype.ext (gval _)
    change (e (g _)).val = _
    rw [eq,h0]
  · intro z
    have H := hb (g z)
    rw [gval,mark] at H
    exact H

variable [T2Space X] {B : T → Realization.Gram} {cut : Compatible P B} {out : Pieces B → X}

theorem noReturn_of_presentation (presentation : External.Presentation cut out)
    (charts : ∀ x, CFMPA.Sharp.LocalHalfSpace (External.rim out) x) :
    NoReturn P :=
  noReturn_of_manifold P fun x => chart_pull (presentation.marked (standard_compatible P))
    (presentation.marked_boundary _) x (charts _)

theorem marked_main [Nonempty T] (presentation : External.Presentation cut out)
    (charts : ∀ x, CFMPA.Sharp.LocalHalfSpace (External.rim out) x) (d : Spec.Seven P) :
    ∃ L : Spec.Edge P → ℝ, Measured P L ∧
      (∀ K : Spec.Edge P → ℝ, (∀ e, 0 < K e) →
        (∀ e, ∑ s ∈ Spec.slots P e, Spec.dihedral P (Real.cosh ∘ K) s = 2*Real.pi) → K = L) ∧
      ∃ h : Spec.Closed P (Real.cosh ∘ L),
        let G := gramOf (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
        let p := gramOf_compatible (Spec.edgeMap P) (Real.cosh ∘ L) h.pos
        Spec.Atlas p ∧ ∃ f : Glued p ≃ₜ X,
          (∀ x : Pieces G, f (Quot.mk (Seam p) x) = out (overall G B x)) ∧
          ∀ x, f x ∈ External.rim out ↔ x ∈ Spec.boundary p := by
  obtain ⟨L,geom,unique⟩ := CFMPA.main P (noReturn_of_presentation P presentation charts) d
  refine ⟨L,(measured_iff P L).mpr geom,fun K hp hs => unique K ⟨hp,hs⟩,?_⟩
  obtain ⟨_,h,_,atlas⟩ := geom
  exact ⟨h,atlas,presentation.marked _,presentation.marked_mk _,presentation.marked_boundary _⟩

end CFMPA.Review
#print axioms CFMPA.Review.noReturn_of_presentation
#print axioms CFMPA.Review.marked_main
