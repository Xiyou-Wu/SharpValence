import Lean_Code.Proofs.Sharp.Null
import Lean_Code.Proofs.Volume.GaussBonnet

/-! R2 L1670–1683. Regular values of the projected faces. Boundary
sheets have measure zero, and actual preimages are counted by the
distinct lifts in the interiors of the triangles. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter
open scoped Classical
variable {Y X F : Type} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (p : ℝ × ℝ → Y)

theorem projected_boundary (t : Triangle) (h : LocalProjection μ p t.points) :
    ∀ᵐ y ∂μ, y ∉ p '' frontier t.points := by
  have H := compact_count μ p (t.compact.of_isClosed_subset isClosed_frontier
    t.compact.isClosed.frontier_subset)
    (fun z hz => h z (t.compact.isClosed.frontier_subset hz))
  have hz : hyperbolic (frontier t.points) = 0 :=
    (withDensity_absolutelyContinuous _ _) (triangle_boundary t)
  have he : (∫ y, count p (frontier t.points) y ∂μ) = 0 := by
    rw [H.2.2.2,Measure.real_def,hz]; simp
  have hn : ∀ y, 0 ≤ count p (frontier t.points) y := fun _ => Nat.cast_nonneg _
  have ha := (integral_eq_zero_iff_of_nonneg hn H.2.2.1).mp he
  filter_upwards [ha] with y hy
  intro hi
  obtain ⟨z,hz,hzy⟩ := hi
  have hp := ncard_pos (H.1 y) |>.mpr ⟨z,hz,hzy⟩
  exact (show 0 < (count p (frontier t.points) y) by unfold count; exact_mod_cast hp).ne' hy

def RegularValue (t : F → Triangle) (y : Y) : Prop :=
  ∀ g, y ∉ p '' frontier (t g).points

theorem regular_ae [Fintype F] (t : F → Triangle)
    (h : ∀ g, LocalProjection μ p (t g).points) :
    ∀ᵐ y ∂μ, RegularValue p t y :=
  ae_all_iff.mpr (fun g => projected_boundary μ p (t g) (h g))

def faceFiber (f : X → Y) (label : X → F) (g : F) (y : Y) :=
  {x | f x = y ∧ label x = g}

structure FaceCharts (t : F → Triangle) (f : X → Y) (label : X → F)
    (β : F → (ℝ × ℝ) → X) : Prop where
  cover : ∀ x, ∃ g z, z ∈ (t g).points ∧ β g z = x
  label_on : ∀ g z, z ∈ interior (t g).points → label (β g z) = g
  injective : ∀ g, InjOn (β g) (interior (t g).points)
  lift : ∀ g z, z ∈ (t g).points → f (β g z) = p z

omit [MeasurableSpace Y] in
theorem regular_fiber {t : F → Triangle} {f : X → Y} {label : X → F}
    {β : F → (ℝ × ℝ) → X} (h : FaceCharts p t f label β)
    {y : Y} (hy : RegularValue p t y) (g : F) :
    BijOn (β g) (fiber p (t g).points y) (faceFiber f label g y) := by
  have H (g z) (hz : z ∈ (t g).points) (he : p z = y) : z ∈ interior (t g).points := by
    by_contra hn
    exact hy g ⟨z,⟨subset_closure hz,hn⟩,he⟩
  refine ⟨fun z hz => ⟨(h.lift _ _ hz.1).trans hz.2,h.label_on _ _ (H _ _ hz.1 hz.2)⟩,
    (h.injective g).mono (fun z hz => H _ _ hz.1 hz.2),?_⟩
  rintro x ⟨hf,hl⟩
  obtain ⟨k,z,hz,rfl⟩ := h.cover x
  have he := (h.lift _ _ hz).symm.trans hf
  have hg := (h.label_on _ _ (H _ _ hz he)).symm.trans hl
  subst k
  exact ⟨z,⟨hz,he⟩,rfl⟩

omit [MeasurableSpace Y] in
theorem regular_count {t : F → Triangle} {f : X → Y} {label : X → F}
    {β : F → (ℝ × ℝ) → X} (h : FaceCharts p t f label β)
    {y : Y} (hy : RegularValue p t y) (g : F) :
    count p (t g).points y = ((faceFiber f label g y).ncard : ℝ) := by
  have H := regular_fiber p h hy g
  rw [count,← H.image_eq,H.injOn.ncard_image]

variable [Fintype F]

theorem target_single {t : F → Triangle} {label : Y → F}
    {β : F → (ℝ × ℝ) → Y} (h : FaceCharts p t id label β)
    (hp : ∀ g, LocalProjection μ p (t g).points) :
    ∀ᵐ y ∂μ, ∑ g, count p (t g).points y = 1 := by
  filter_upwards [regular_ae μ p t hp] with y hy
  rw [Finset.sum_eq_single (label y)]
  · rw [regular_count p h hy]
    simp only [Nat.cast_eq_one,ncard_eq_one]
    exact ⟨y,by ext z; simp [faceFiber]; exact congrArg label⟩
  · intro g _ hg
    rw [regular_count p h hy]
    have he : faceFiber id label g y = ∅ := by
      ext z
      simp only [faceFiber,mem_setOf_eq,id_eq,notMem_empty,iff_false]
      rintro ⟨rfl,he⟩
      exact hg he.symm
    rw [he]; simp
  · simp

variable {V G U : Type} [Fintype V] [Fintype G] [Fintype U]

/-- Analytic version, with actual preimages counted by the regular-value
definition of degree. Both surfaces may have loops and multiple edges. -/
theorem hyperbolic_surface (t : F → Triangle) (v : Dart F → V)
    (next : Equiv.Perm (Dart F)) (hv : ∀ j, v (next j) = v j)
    (η : F → ℝ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (r : Dart F → Angle)
    (hr : ∀ j, ((η j.1 * (t j.1).angle j.2 : ℝ) : Angle) = r (next j) - r j)
    (u : G → Triangle) (w : Dart G → U)
    (d χX χY : ℤ)
    (hx : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : 2*χY = 2*(Fintype.card U : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex w (fun j => (u j.1).angle j.2) y = 2*π)
    (hp : ∀ g, LocalProjection μ p (t g).points)
    (hq : ∀ g, LocalProjection μ p (u g).points)
    {f : X → Y} {label : X → F} {β : F → (ℝ × ℝ) → X}
    (h : FaceCharts p t f label β)
    {l : Y → G} {γ : G → (ℝ × ℝ) → Y} (hc : FaceCharts p u id l γ)
    (hdeg : ∀ y, RegularValue p t y →
      ∑ g, η g * ((faceFiber f label g y).ncard : ℝ) = d) :
    ∃ k : V → ℤ, (∀ a, atVertex v (fun j => η j.1 * (t j.1).angle j.2) a = 2*π*k a) ∧
      (reversals η : ℤ) + ∑ a, (k a - 1) = d*χY - χX := by
  have H := gauss_bonnet μ p u w χY hy ht hq (target_single μ p hc hq)
  have he : ∀ᵐ y ∂μ, ∑ g, η g * count p (t g).points y = d := by
    filter_upwards [regular_ae μ p t hp] with y hy
    simp only [regular_count p h hy,hdeg y hy]
  have hh := signed_degree μ p t d χY η hp he H
  choose k hk using winding_integer v next hv r _ hr
  exact ⟨k,hk,turn_area v _ k hk η _ hs (fun g => (t g).signed _) d χX χY hx hh⟩

end CFMPA.Sharp
