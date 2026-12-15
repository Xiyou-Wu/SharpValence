import Lean_Code.Proofs.Family.SourceVertex

/-! R2 Lemma 7.2 indexed by actual points of the source surface.
The Euler count uses the range of the projected corners, the quotient
of the paired sides and the given triangular faces. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F]

def actualEuler {t : F → Triangle} {β : F → Plane → X} (a : SideAtlas t β) : ℤ :=
  ((range (projectedCorner t β)).ncard : ℤ) - Nat.card (SurfaceEdges a) + Fintype.card F

theorem actualEuler_eq {t : F → Triangle} {β : F → Plane → X} (a : SideAtlas t β) :
    sourceEuler a (actualVertex t β) = actualEuler a := by
  rw [sourceEuler,actualEuler,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := F)]

theorem actualEuler_twice {t : F → Triangle} {β : F → Plane → X} (a : SideAtlas t β) :
    2 * actualEuler a = 2 * ((range (projectedCorner t β)).ncard : ℤ) - Fintype.card F := by
  have he := source_side_count a
  rw [Nat.card_eq_fintype_card (α := F)] at he
  unfold actualEuler
  omega

variable [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [CompactSpace Y]

theorem lemma72_actual (p : Plane → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (o : H) (hX : SurfaceAtlas X) (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (β : F → Plane → X) (hb : ∀ i, ContinuousOn (β i) (t i).points)
    (cover : ∀ x, ∃ i z, z ∈ (t i).points ∧ β i z = x)
    (lift : ∀ i z, z ∈ (t i).points → f (β i z) = p z)
    (a : SideAtlas t β) (ho : OrientedSides a (fun g => (η g : ℝ)))
    (hquot : GluedSides a) :
    (∃ x, RegularValue p t x) ∧
    ∃ (d : ℤ) (k : ActualVertex t β → ℤ),
      (∀ y, RegularValue p t y →
        ∑ i, η i * (({x : X | f x = y ∧
          x ∈ β i '' interior (t i).points}).ncard : ℤ) = d) ∧
      (∀ v, (∑ j : Dart F with projectedCorner t β j = v.val,
          (η j.1 : ℝ) * (t j.1).angle j.2) = 2*π*k v) ∧
      (reversals (fun i => (η i : ℝ)) : ℤ) +
        (∑ᶠ u, (k u - 1)) = d*surfaceEuler p o - actualEuler a ∧
      (d = 1 → actualEuler a = surfaceEuler p o → (∀ v, 0 < k v) →
        (∀ g, η g = 1) ∧ (∀ v, k v = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  obtain ⟨next,hn⟩ := ho.next_exists
  obtain ⟨hr,d,k,hdeg,hk,hχ,hs⟩ := lemma72 p hp D' hd direct o hX f hf t η hs β hb cover
    hquot.inside lift a ho next hn
  let e := vertexEquiv hquot hn
  have eq := (actual_euler hquot hn).trans (actualEuler_eq a)
  rw [eq] at hχ hs
  refine ⟨hr,d,k ∘ e.symm,hdeg,?_,?_,?_⟩
  · intro v
    rw [Function.comp_apply,← hk]
    unfold atVertex
    have H (j : Dart F) : projectedCorner t β j = v.val ↔ sourceVertex next j = e.symm v := by
      rw [← e.apply_eq_iff_eq_symm_apply]
      change (e (sourceVertex next j)).val = v.val ↔ e (sourceVertex next j) = v
      exact ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter,H]
  · haveI := Fintype.ofFinite (SurfaceVertices next)
    haveI := Fintype.ofFinite (ActualVertex t β)
    rw [finsum_eq_sum_of_fintype] at hχ ⊢
    rw [← hχ]
    exact congrArg (_ + ·) (Equiv.sum_comp e.symm (fun u => k u - 1))
  intro hd he hp'
  obtain ⟨ha,hb,hc⟩ := hs hd he (fun v => by simpa using hp' (e v))
  exact ⟨ha,fun v => hb _,hc⟩

end CFMPA.Sharp
