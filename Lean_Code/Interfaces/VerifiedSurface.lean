import Lean_Code.Proofs.Family.SourceLemma
import Lean_Code.Interfaces.UniformCover

/-! Independent statement of R2 Lemma 7.2, with a prescribed degree counted
at one regular value. Vertex sums use exactly the corners at a given
point of X. The formula expands both Euler counts and the reversal count. -/
noncomputable section
namespace CFMPA.Review.Surface
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector CFMPA.Sharp Real Set Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]

theorem turn_area (p : Plane → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (o : H) (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X (Fin 2 → ℝ), x ∈ e.source)
    (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (β : F → Plane → X) (hb : ∀ i, ContinuousOn (β i) (t i).points)
    (cover : ∀ x, ∃ i z, z ∈ (t i).points ∧ β i z = x)
    (lift : ∀ i z, z ∈ (t i).points → f (β i z) = p z)
    (a : SideAtlas t β) (ho : OrientedSides a (fun g => (η g : ℝ)))
    (hquot : GluedSides a)
    (y : Y) (hy : ∀ i, y ∉ p '' frontier (t i).points)
    (d : ℤ) (hdeg : ∑ i, η i * (({x : X | f x = y ∧
        x ∈ β i '' interior (t i).points}).ncard : ℤ) = d) :
    let χX := ((range (projectedCorner t β)).ncard : ℤ) -
      Nat.card (SurfaceEdges a) + Fintype.card F
    let χY := (Nat.card (QuotVertex (Deck p) o p) : ℤ) - Nat.card (Edge (Deck p) o) / 2
    let neg := (Finset.univ.filter (fun i => η i = -1)).card
    ∃ k : ↥(range (projectedCorner t β)) → ℤ,
      (∀ z, (∀ i, z ∉ p '' frontier (t i).points) →
        ∑ i, η i * (({x : X | f x = z ∧
          x ∈ β i '' interior (t i).points}).ncard : ℤ) = d) ∧
      (∀ v, (∑ j : CFMPA.Sharp.Dart F with projectedCorner t β j = v.val,
          (η j.1 : ℝ) * (t j.1).angle j.2) = 2*π*k v) ∧
      (neg : ℤ) + (∑ᶠ u, (k u - 1)) = d*χY - χX ∧
      (d = 1 → χX = χY → (∀ v, 0 < k v) →
        neg = 0 ∧ (∀ g, η g = 1) ∧ (∀ v, k v = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  obtain ⟨_,u,k,deg,angles,area,homeo⟩ :=
    lemma72_actual p hp D' hd direct o hX f hf t η hs β hb cover lift a ho hquot
  have e : u = d := (deg y hy).symm.trans hdeg
  subst u
  have nr : reversals (fun i => (η i : ℝ)) =
      (Finset.univ.filter (fun i => η i = -1)).card := by
    unfold reversals
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    norm_cast
  rw [nr] at area
  refine ⟨k,deg,angles,area,?_⟩
  intro hd1 hχ hpos
  have eh := homeo hd1 hχ hpos
  exact ⟨by simp [eh.1],eh⟩

#print axioms turn_area
#print axioms CFMPA.Sharp.lemma72_actual
#print axioms CFMPA.Sharp.euler_center
#print axioms CFMPA.Development.uniform_cover
end CFMPA.Review.Surface
