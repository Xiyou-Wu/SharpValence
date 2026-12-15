import Lean_Code.Proofs.Global.ModelBound
import Lean_Code.Proofs.Global.Minimal
import Lean_Code.Proofs.Global.Onto
import Lean_Code.Proofs.Volume.Classify
import Lean_Code.Proofs.Family.WeakBuild
import Lean_Code.Proofs.Cover.StraightLift
import Lean_Code.Proofs.Descent.Strict

/-! Complexity bound by straightening all tetrahedra of a competing
triangulation. Only the original decomposition needs the wall model. -/
noncomputable section
namespace CFMPA.Complexity
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Kernel CFMPA.Family.Weak
open scoped Classical
variable {T U : Type} [Fintype T] [Fintype U]
  {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}

theorem straighten (M : Model c d) (Q : Pairing U) (s : Same P Q) :
    (∑ t, Density.volume (A t)) ≤ Fintype.card U * Oct.v8 := by
  obtain ⟨e₀,h₀⟩ := s
  let e := e₀.trans (gluedHomeomorph (standard_compatible P) c)
  have hb (x) : e x ∈ boundary c ↔ x ∈ boundary (standard_compatible Q) :=
    (CFMPA.Descent.Marking.boundary_iff (standard_compatible P) c (e₀ x)).trans (h₀ x)
  obtain ⟨F,L,hF,hp,hL,hd⟩ := M.lifts Q e (fun x hx => (hb x).mpr hx)
  let G := fun u => Straight.F M.hn M.strict (L u) (F u)
  have hc (u) : Continuous (G u) := Straight.continuous_F _ _ _ _ (hF u)
  have hf := M.straight_lift Q e hb F G L hF hp hL (by
    intro u i
    obtain ⟨d,hd,hj,hx,hπ⟩ := hd u i
    refine ⟨d,hd,hx,?_,hπ⟩
    intro x
    let x' := ((standard_compatible Q) u i).faceEquiv x
    apply Straight.equiv M.hn M.strict (L u) (F u) (Model.onFace x) (L (Q.mate u i))
      (F (Q.mate u i)) (Model.onFace x') d hd (Q.label u i) _ _ (hx x)
    · exact fun j => move_at (Q.label u i) x.val j
    intro j h
    exact hj j (by rintro rfl; exact h x.property.2)) hc
      (fun u i x h => Straight.cut _ _ _ _ x i h)
  obtain ⟨f,cf,hw,⟨C,hC,h⟩,ho⟩ := hf
  apply Density.Transport.model_bound M G hc _ (fun u => Straight.classify _ _ _ _)
  intro z
  obtain ⟨p,rfl⟩ := M.proj.onto z
  obtain ⟨q,rfl⟩ := Chamber.onto M.hn f cf hw hC h p
  obtain ⟨u,x,he⟩ := ho q
  exact ⟨u,x,he.symm⟩

theorem orientable_bound [Nonempty T] (P : Pairing T) (Q : Pairing U)
    (conn : Volume.FaceConnected P) (o : Orientable P) (sev : Seven P) {L : Edge P → ℝ}
    (g : Geometry P L) (s : Same P Q) : physical P L ≤ Fintype.card U * Oct.v8 := by
  have hp : ∀ i, 1 < (Real.cosh ∘ L) i := fun i => Local.cosh_gt (g.1 i)
  obtain ⟨d,⟨M⟩⟩ := Family.Weak.exists_model P conn o sev g hp
  rw [physical_eq P g hp]
  exact straighten M Q s

end CFMPA.Complexity
