import Lean_Code.Proofs.Cover.Reindex

/-! R2 Proposition 3.1. Actual successive exterior surfaces, their
stellar subdivision certificates, and the induced homeomorphisms
fixing every old vertex in stable coordinates. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}
open CFMP7.Combinatorics.StepTower Layers
attribute [local instance] Stage.finite Stage.live

theorem Refines.realize [Fintype V] {S T : Surface V} (h : Refines S T) :
    ∃ e : ↥(body S) ≃ₜ ↥(body T), ∀ (x : ↥(body S)) (i : V),
      x.val = Pi.single i 1 → (e x).val = x.val := by
  induction h with
  | refl S => exact ⟨Homeomorph.refl _,fun _ _ _ => rfl⟩
  | trans _ _ left right =>
    obtain ⟨e,he⟩ := left
    obtain ⟨g,hg⟩ := right
    exact ⟨e.trans g,fun x i hx => (hg (e x) i ((he x i hx).trans hx)).trans (he x i hx)⟩
  | face R A z card free new away =>
    obtain ⟨m⟩ := face_move R A z card free new away
    exact ⟨m.homeo,m.fixed⟩
  | edge R x y a b z nd free new away =>
    obtain ⟨m⟩ := edge_move R x y a b z nd free new away
    exact ⟨m.homeo,m.fixed⟩

variable {U : Type} [Fintype U] {A : Flags.Pairing U} {src dst : Stage A}
  (g : Generation src dst)

def front (src : Stage A) := body (outside src.ball)

theorem refines : Refines ((Set.image g.inc) '' outside src.ball) (outside dst.ball) := by
  rw [← outside_enlarge]
  exact subdivide g.layer g.full g.done

theorem homeo :
    ∃ e : ↥(front src) ≃ₜ ↥(front dst), ∀ (x : ↥(front src)) (i : src.V),
      x.val = Pi.single i 1 → (e x).val = Pi.single (g.inc i) 1 := by
  have H := refines g
  rw [← outside_enlarge] at H
  obtain ⟨e,he⟩ := H.realize
  exact ⟨(reindex g.inc).trans e,fun x i hx =>
    (he _ _ (reindex_vertex g.inc x i hx)).trans (reindex_vertex g.inc x i hx)⟩

theorem old_vertex (src : Stage A) (i : src.V) : Pi.single i (1:ℝ) ∈ front src := by
  obtain ⟨a,b,h⟩ := src.ok.2.1 i
  refine ⟨fun j => ?_,?_,_,⟨_,_,_,h,rfl⟩,fun j hj => ?_⟩
  · simp [Pi.single_apply];split <;> norm_num
  · simp [Pi.single_apply]
  by_cases he : j = i
  · exact Or.inl he
  exact (hj (Pi.single_eq_of_ne he _)).elim

def vertex (src : Stage A) (i : src.V) : ↥(front src) := ⟨_,old_vertex src i⟩

theorem subdivision (s : Series A) (n : ℕ) :
    Refines ((Set.image (s.next n).inc) '' outside (s.stage n).ball)
      (outside (s.stage (n+1)).ball) ∧
    ∃ e : ↥(front (s.stage n)) ≃ₜ ↥(front (s.stage (n+1))), ∀ i,
      e (vertex _ i) = vertex _ ((s.next n).inc i) := by
  obtain ⟨e,he⟩ := homeo (s.next n)
  exact ⟨refines _,e,fun i => Subtype.ext (he _ i rfl)⟩

end CFMPA.Cover.Stellar
