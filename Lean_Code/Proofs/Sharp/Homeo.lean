import Lean_Code.Proofs.Sharp.Puncture

/-! R2 Lemma 7.2. A one-sheeted, positively oriented surface map is a
homeomorphism. The only required local openness checks occur away from
the finite set of vertex images. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F]

theorem face_card (f : X → Y) (label : X → F) (y : Y) (hi : (f ⁻¹' {y}).Finite) :
    ∑ g, (faceFiber f label g y).ncard = (f ⁻¹' {y}).ncard := by
  let s := hi.toFinset
  have he (g) : faceFiber f label g y = ↑(s.filter fun x => label x = g) := by
    ext x; simp [faceFiber,s]
  have H := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ) (g := label)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simpa only [he,ncard_coe_finset,Finset.sum_const,smul_eq_mul,mul_one,s,
    ncard_eq_toFinset_card _ hi] using H

variable [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (p : ℝ × ℝ → Y)

theorem finite_preimages {t : F → Triangle} {f : X → Y} {label : X → F}
    {β : F → (ℝ × ℝ) → X} (h : FaceCharts p t f label β)
    (hp : ∀ g, LocalProjection μ p (t g).points) (y : Y) : (f ⁻¹' {y}).Finite := by
  have hm (g) := (compact_count μ p (t g).compact (hp g)).1 y
  refine (finite_iUnion (fun g => (hm g).image (β g))).subset ?_
  intro x hx
  obtain ⟨g,z,hz,rfl⟩ := h.cover x
  exact mem_iUnion.mpr ⟨g,z,⟨hz,(h.lift _ _ hz).symm.trans hx⟩,rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space X] [T2Space Y] [μ.IsOpenPosMeasure]
    {V G U : Type} [Fintype V] [Fintype G] [Fintype U]

theorem hyperbolic_homeo (t : F → Triangle) (v : Dart F → V)
    (next : Equiv.Perm (Dart F)) (hv : ∀ j, v (next j) = v j)
    (η : F → ℝ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (r : Dart F → Angle)
    (hr : ∀ j, ((η j.1 * (t j.1).angle j.2 : ℝ) : Angle) = r (next j) - r j)
    (u : G → Triangle) (w : Dart G → U) (χ : ℤ)
    (hx : 2*χ = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : 2*χ = 2*(Fintype.card U : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex w (fun j => (u j.1).angle j.2) y = 2*π)
    (hp : ∀ g, LocalProjection μ p (t g).points)
    (hq : ∀ g, LocalProjection μ p (u g).points)
    {f : X → Y} {label : X → F} {β : F → (ℝ × ℝ) → X}
    (h : FaceCharts p t f label β)
    {l : Y → G} {γ : G → (ℝ × ℝ) → Y} (hc : FaceCharts p u id l γ)
    (hdeg : ∀ y, RegularValue p t y →
      ∑ g, η g * ((faceFiber f label g y).ncard : ℝ) = 1)
    (hpos : ∀ a, 0 < atVertex v (fun j => η j.1 * (t j.1).angle j.2) a)
    (hf : Continuous f) (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ z ∈ U, z ≠ x)
    (hY : Punctured Y) {B : Set Y} (hb : B.Finite)
    (ho : (∀ g, η g = 1) → ∀ x, f x ∉ B → ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)) :
    (∀ g, η g = 1) ∧ (∀ a, atVertex v (fun j => η j.1 * (t j.1).angle j.2) a = 2*π) ∧
      ∃ e : X ≃ₜ Y, ⇑e = f := by
  obtain ⟨k,hk,hk'⟩ := hyperbolic_surface μ p t v next hv η hs r hr u w 1 χ χ hx hy ht hp hq
    h hc (by simpa using hdeg)
  have hkpos (a) : 0 < k a := by
    have H := hpos a
    rw [hk] at H
    exact_mod_cast pos_of_mul_pos_right H (by positivity)
  obtain ⟨hη,h1⟩ := no_reversals η hs k hkpos (by simpa using hk')
  have hi := finite_preimages μ p h hp
  have hop := open_remove_vertices f hf hX hY hi hb (ho hη)
  refine ⟨hη,fun a => by rw [hk,h1]; simp,homeo_of_dense_sheet f hf hop ?_⟩
  apply Measure.dense_of_ae (μ := μ)
  filter_upwards [regular_ae μ p t hp] with y hy
  have H := hdeg y hy
  simp only [hη,one_mul] at H
  have hcard : (f ⁻¹' {y}).ncard = 1 := by
    rw [← face_card f label y (hi y)]
    exact_mod_cast H
  obtain ⟨x,he⟩ := ncard_eq_one.mp hcard
  exact ⟨x,show x ∈ f ⁻¹' {y} from he.symm ▸ mem_singleton x,
    fun z hz => show z ∈ ({x} : Set X) from he ▸ (show z ∈ f ⁻¹' {y} from hz)⟩

end CFMPA.Sharp
