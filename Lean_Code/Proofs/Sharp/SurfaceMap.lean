import Lean_Code.Proofs.Sharp.Metric
import Lean_Code.Proofs.Global.NextCorner
import Lean_Code.Proofs.Hessian.DirTangent

/-! R2 Lemma 7.2. The source is given by its actual cut triangles,
paired side parametrizations and induced orientations. The hyperbolic
target is given by a covering of the upper half-plane locally preserving
cosh distance. No assumptions on degree, area, angle transport, covering
multiplicities, local openness, or a target triangulation. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]

theorem lemma72 (p : Plane → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (o : H) (hX : SurfaceAtlas X) (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (β : F → Plane → X) (hb : ∀ i, ContinuousOn (β i) (t i).points)
    (cover : ∀ x, ∃ i z, z ∈ (t i).points ∧ β i z = x)
    (inside : ∀ i j z w, z ∈ interior (t i).points → w ∈ interior (t j).points →
      β i z = β j w → i = j ∧ z = w)
    (lift : ∀ i z, z ∈ (t i).points → f (β i z) = p z)
    (a : SideAtlas t β) (ho : OrientedSides a (fun g => (η g : ℝ)))
    (next : Equiv.Perm (Dart F)) (hn : ho.Next next) :
    (∃ x, RegularValue p t x) ∧
    ∃ (d : ℤ) (k : SurfaceVertices next → ℤ),
      (∀ y, RegularValue p t y →
        ∑ i, η i * (({x : X | f x = y ∧
          x ∈ β i '' interior (t i).points}).ncard : ℤ) = d) ∧
      (∀ a, atVertex (sourceVertex next) (fun j => (η j.1 : ℝ) * (t j.1).angle j.2) a =
        2*π*k a) ∧
      (reversals (fun i => (η i : ℝ)) : ℤ) +
        (∑ᶠ u, (k u - 1)) = d*surfaceEuler p o - sourceEuler a (sourceVertex next) ∧
      (d = 1 → sourceEuler a (sourceVertex next) = surfaceEuler p o → (∀ v, 0 < k v) →
        (∀ g, η g = 1) ∧ (∀ v, k v = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  obtain ⟨label,h⟩ := label_exists p f t β cover inside lift
  have act := deck_action p hp D' hd
  have he (i) : (η i : ℝ) = 1 ∨ (η i : ℝ) = -1 := by
    rcases hs i with e|e <;> simp [e]
  obtain ⟨ha⟩ := tangent_atlas hp act direct (oriented_corner ho hp h he hn)
  obtain ⟨hr,d,k,hdeg,H⟩ :=
    surface_metric p hp D' hd direct o hX f hf t next η hs ha label β h hb a ho
  refine ⟨hr,d,k,fun y hy => ?_,H⟩
  have eq (i) : {x : X | f x = y ∧ x ∈ β i '' interior (t i).points} =
      faceFiber f label i y := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨hx,h.label_on i z hz⟩
    · rintro ⟨hx,hl⟩
      obtain ⟨j,z,hz,rfl⟩ := cover x
      have hi : z ∈ interior (t j).points := by
        by_contra hn
        exact hy j ⟨z,⟨subset_closure hz,hn⟩,(lift j z hz).symm.trans hx⟩
      rw [h.label_on _ _ hi] at hl
      subst j
      exact ⟨hx,z,hi,rfl⟩
  simp only [eq]
  exact hdeg y hy

end CFMPA.Sharp
