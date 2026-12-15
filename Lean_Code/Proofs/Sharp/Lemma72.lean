import Lean_Code.Proofs.Sharp.Tangent

/-! R2 Lemma 7.2. The integer degree is the signed count over any one
regular value. Independence from the value is proved, including when
several projected edges meet away from vertices. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X Y F G V U : Type} [Fintype F] [Fintype G] [Fintype V] [Fintype U]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [ConnectedSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]

def localDegrees (f : X → Y) (label : X → F) (η : F → ℤ) (y : Y) :=
  ∑ i, η i * ((faceFiber f label i y).ncard : ℤ)

theorem turn_surface (μ : Measure Y) [IsFiniteMeasure μ] (p : Plane → Y)
    (hcover : IsCoveringMap (fun x : {x : Plane // 0 < x.2} => p x.val))
    (hmetric : IsometricProjection μ p {z | 0 < z.2})
    (hX : SurfaceAtlas X) (hY : SurfaceAtlas Y)
    (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (v : Dart F → V)
    (next : Equiv.Perm (Dart F)) (hv : ∀ j, v (next j) = v j)
    (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (ha : TangentAtlas t next (fun g => (η g : ℝ)))
    (u : G → Triangle) (w : Dart G → U)
    (χX χY : ℤ)
    (hx : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : 2*χY = 2*(Fintype.card U : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex w (fun j => (u j.1).angle j.2) y = 2*π)
    (label : X → F) (β : F → Plane → X) (h : FaceCharts p t f label β)
    (hb : ∀ i, ContinuousOn (β i) (t i).points) (a : SideAtlas t β)
    (hd : Sided p a (fun g => (η g : ℝ)))
    (l : Y → G) (γ : G → Plane → Y) (hc : FaceCharts p u id l γ) :
    (∃ x, RegularValue p t x) ∧
    ∃ (d : ℤ) (k : V → ℤ),
      (∀ y, RegularValue p t y → localDegrees f label η y = d) ∧
      (∀ a, atVertex v (fun j => (η j.1 : ℝ) * (t j.1).angle j.2) a = 2*π*k a) ∧
      (reversals (fun i => (η i : ℝ)) : ℤ) + ∑ a, (k a - 1) = d*χY - χX ∧
      (d = 1 → χX = χY → (∀ a, 0 < k a) →
        (∀ g, η g = 1) ∧ (∀ a, k a = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  let ε := fun i => (η i : ℝ)
  have he (i) : ε i = 1 ∨ ε i = -1 := by rcases hs i with e|e <;> simp [ε,e]
  have H := hmetric.local_area
  have hp (g) : LocalProjection μ p (t g).points := fun z hz => H _ ((t g).positive hz)
  haveI := projection_positive (projection_local hcover) hc H
  have hn : Dense {z | RegularValue p t z} := Measure.dense_of_ae (regular_ae μ p t hp)
  obtain ⟨x,hx'⟩ := hn.nonempty
  let d := localDegrees f label η x
  have hdeg (y) (hy : RegularValue p t y) : ∑ i, ε i * ((faceFiber f label i y).ncard : ℝ) = d := by
    rw [count_constant μ (projection_local hcover) hp hY ε h a he hd hx' y hy]
    simp [d,localDegrees,ε]
  obtain ⟨k,hk,hk',hh⟩ := surface_formula μ p hcover hmetric hX hY f hf t v next hv ε he
    (fun j => direction (ha.map j (inward t ε j))) (tangent_turn t next ε he ha)
    u w d χX χY hx hy ht label β h hb a l γ hc hdeg
  refine ⟨⟨x,hx'⟩,d,k,?_,hk,hk',?_⟩
  · intro y hy
    apply Int.cast_injective (α := ℝ)
    simpa [localDegrees,ε] using hdeg y hy
  intro h1 h2 h3
  obtain ⟨hε,H⟩ := hh h1 h2 h3
  exact ⟨fun g => by simpa [ε] using hε g,H⟩

end CFMPA.Sharp
