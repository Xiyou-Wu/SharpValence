import Lean_Code.Proofs.Sharp.Regular
import Lean_Code.Proofs.Volume.AreaMetric
import Mathlib.Topology.Covering.Basic

/-! R2 Lemma 7.2. A double interior point would give an open set
of double values. The argument includes two lifts of a single face. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Set Topology Filter

theorem disjoint_interiors {X Y F : Type} [TopologicalSpace Y] {p : ℝ × ℝ → Y}
    {t : F → Triangle} {f : X → Y} {label : X → F} {β : F → (ℝ × ℝ) → X}
    (h : FaceCharts p t f label β)
    (ho : ∀ z, 0 < z.2 → ∀ U ∈ 𝓝 z, p '' U ∈ 𝓝 (p z))
    (hs : Dense {y | ∃! x, f x = y}) (i j : F)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ∀ z ∈ e.source, p (e z) = p z) (x : ℝ × ℝ) (hx : x ∈ e.source)
    (hne : i ≠ j ∨ x ≠ e x) :
    ∀ᶠ z in 𝓝 x, z ∈ interior (t i).points → e z ∉ interior (t j).points := by
  let W := {z | i ≠ j ∨ z ≠ e z}
  have hw : W ∈ 𝓝 x := by
    rcases hne with hh | hh
    · exact Eventually.of_forall fun _ => Or.inl hh
    have hu := (continuousAt_id.sub (e.continuousAt hx)).eventually_ne (sub_ne_zero.mpr hh)
    filter_upwards [hu] with y hy
    exact Or.inr (sub_ne_zero.mp hy)
  filter_upwards [e.open_source.mem_nhds hx, eventually_eventually_nhds.mpr hw] with z hz hz'
  intro zi zj
  let U := e.source ∩ W ∩ interior (t i).points ∩ e ⁻¹' interior (t j).points
  have hm : U ∈ 𝓝 z :=
    inter_mem (inter_mem (inter_mem (e.open_source.mem_nhds hz) hz') (isOpen_interior.mem_nhds zi))
      ((e.continuousAt hz) (isOpen_interior.mem_nhds zj))
  obtain ⟨y,hy,u,⟨⟨⟨hu,hw⟩,hi⟩,hj⟩,eq⟩ :=
    hs.inter_nhds_nonempty (ho z ((t i).positive (interior_subset zi)) U hm)
  have same := ExistsUnique.unique hy ((h.lift i u (interior_subset hi)).trans eq)
    ((h.lift j (e u) (interior_subset hj)).trans ((he _ hu).trans eq))
  have ij := (h.label_on _ _ hi).symm.trans ((congrArg label same).trans (h.label_on _ _ hj))
  subst j
  exact (hw.resolve_left (not_not.mpr rfl)) (h.injective _ hi hj same)

theorem projection_open {Y : Type} [TopologicalSpace Y] {p : ℝ × ℝ → Y}
    (h : ∀ x : ℝ × ℝ, 0 < x.2 → ∃ e : OpenPartialHomeomorph (ℝ × ℝ) Y,
      x ∈ e.source ∧ ∀ z ∈ e.source, e z = p z) :
    ∀ z, 0 < z.2 → ∀ U ∈ 𝓝 z, p '' U ∈ 𝓝 (p z) := by
  intro z hz U hU
  obtain ⟨e,he,hp⟩ := h z hz
  rw [← hp z he]
  exact mem_of_superset (e.image_mem_nhds he (inter_mem hU (e.open_source.mem_nhds he)))
    (by rintro _ ⟨x,⟨hx,hs⟩,rfl⟩; exact ⟨x,hx,(hp x hs).symm⟩)

theorem projection_open_of_cover {Y : Type} [TopologicalSpace Y] {p : ℝ × ℝ → Y}
    (h : IsCoveringMap (fun x : {x : ℝ × ℝ // 0 < x.2} => p x.val)) :
    ∀ z, 0 < z.2 → ∀ U ∈ 𝓝 z, p '' U ∈ 𝓝 (p z) := by
  intro z hz U hU
  exact mem_of_superset (h.isOpenMap.image_mem_nhds
    (continuous_subtype_val.continuousAt (x := ⟨z,hz⟩) hU))
    (by rintro _ ⟨x,hx,rfl⟩;exact ⟨x.val,hx,rfl⟩)

theorem open_projection {Y : Type} [TopologicalSpace Y] {p : ℝ × ℝ → Y}
    (hp : IsLocalHomeomorphOn p {z | 0 < z.2}) :
    ∀ z, 0 < z.2 → ∀ U ∈ 𝓝 z, p '' U ∈ 𝓝 (p z) := by
  intro z hz U hU
  rw [← hp.map_nhds_eq hz]
  exact image_mem_map hU

theorem projection_local {Y : Type} [TopologicalSpace Y] {p : ℝ × ℝ → Y}
    (h : IsCoveringMap (fun x : {x : ℝ × ℝ // 0 < x.2} => p x.val)) :
    IsLocalHomeomorphOn p {z | 0 < z.2} := by
  let s := {z : ℝ × ℝ | 0 < z.2}
  have ho : IsOpen s := isOpen_lt continuous_const continuous_snd
  have hh : IsLocalHomeomorphOn (p ∘ (Subtype.val : s → ℝ × ℝ)) univ :=
    h.isLocalHomeomorph.isLocalHomeomorphOn
  have H := hh.of_comp_right ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  rwa [image_univ,Subtype.range_coe] at H

end CFMPA.Sharp
