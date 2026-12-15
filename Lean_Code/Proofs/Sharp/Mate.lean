import Mathlib.Topology.IsLocalHomeomorph
import Lean_Code.Proofs.Sharp.Seam

/-! R2 Lemma 7.2. Side matching described by the germs of the two
boundary arcs in the source. Local inverse charts of the covering
derive the equality of the lifted boundary germs in one plane. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Plane := ℝ × ℝ

def ArcMatch (A B : Set Plane) (a b : Plane → X) (x y : Plane) :=
  ∀ U ∈ 𝓝 y, ∀ᶠ z in 𝓝 x, z ∈ frontier A →
    ∃ w ∈ U, w ∈ frontier B ∧ a z = b w

def PairedArcs (t : F → Triangle) (β : F → Plane → X) :=
  ∃ K : F → Set Plane, (∀ i, (K i).Finite) ∧
  ∀ i x, x ∈ frontier (t i).points → x ∉ K i →
    ∃ j y, y ∈ frontier (t j).points ∧ (i ≠ j ∨ x ≠ y) ∧ β i x = β j y ∧
      ArcMatch (t i).points (t j).points (β i) (β j) x y ∧
      ArcMatch (t j).points (t i).points (β j) (β i) y x

variable {p : Plane → Y} {t : F → Triangle} {f : X → Y} {label : X → F}
    {β : F → Plane → X}

omit [TopologicalSpace X] in
theorem change_lift (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    {x y : Plane} (hx : 0 < x.2) (hy : 0 < y.2) (h : p x = p y) :
    ∃ e : OpenPartialHomeomorph Plane Plane, x ∈ e.source ∧ e x = y ∧
      ∀ z ∈ e.source, p (e z) = p z := by
  obtain ⟨a,ha,ea⟩ := hp x hx
  obtain ⟨b,hb,eb⟩ := hp y hy
  have H : a x = b y := (congrFun ea x).symm.trans (h.trans (congrFun eb y))
  refine ⟨a.trans b.symm,⟨ha,show a x ∈ b.target from H.symm ▸ b.map_source hb⟩,?_,?_⟩
  · exact (congrArg b.symm H).trans (b.left_inv hb)
  intro z hz
  exact (congrFun eb _).trans ((b.right_inv hz.2).trans (congrFun ea z).symm)

omit [TopologicalSpace X] in
theorem matching_lifts (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (h : FaceCharts p t f label β) (i j : F) (e : OpenPartialHomeomorph Plane Plane)
    (he : ∀ z ∈ e.source, p (e z) = p z)
    (x : Plane) (hx : x ∈ e.source)
    (hy : e x ∈ frontier (t j).points)
    (hm : ArcMatch (t i).points (t j).points (β i) (β j) x (e x)) :
    ∀ᶠ z in 𝓝 x, z ∈ frontier (t i).points → e z ∈ frontier (t j).points := by
  obtain ⟨a,ha,ea⟩ := hp _ ((t j).positive ((t j).compact.isClosed.frontier_subset hy))
  have hh := a.open_source.mem_nhds ha
  filter_upwards [e.open_source.mem_nhds hx,hm _ hh,(e.continuousAt hx) hh] with z hz hm hz'
  intro hi
  obtain ⟨w,hw,hb,heq⟩ := hm hi
  have H : e z = w := by
    apply a.injOn hz' hw
    rw [← ea,he z hz,← h.lift i z ((t i).compact.isClosed.frontier_subset hi),
      ← h.lift j w ((t j).compact.isClosed.frontier_subset hb),heq]
  exact H.symm ▸ hb

omit [TopologicalSpace X] in
theorem matching_iff (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (h : FaceCharts p t f label β) (i j : F) (e : OpenPartialHomeomorph Plane Plane)
    (he : ∀ z ∈ e.source, p (e z) = p z)
    (x : Plane) (hs : x ∈ e.source)
    (hx : x ∈ frontier (t i).points) (hy : e x ∈ frontier (t j).points)
    (hm : ArcMatch (t i).points (t j).points (β i) (β j) x (e x))
    (hm' : ArcMatch (t j).points (t i).points (β j) (β i) (e x) x) :
    ∀ᶠ z in 𝓝 x, z ∈ frontier (t i).points ↔ e z ∈ frontier (t j).points := by
  have H (w) (hw : w ∈ e.symm.source) : p (e.symm w) = p w :=
    (he _ (e.symm.map_source hw)).symm.trans (congrArg p (e.right_inv hw))
  have hf := matching_lifts hp h i j e he x hs hy hm
  have hr := matching_lifts hp h j i e.symm H (e x) (e.map_source hs)
    (by rwa [e.left_inv hs]) (by rwa [e.left_inv hs])
  filter_upwards [hf,e.open_source.mem_nhds hs,(e.continuousAt hs).eventually hr]
    with z hf hz hr
  exact ⟨hf,fun h => by simpa [e.left_inv hz] using hr h⟩

end CFMPA.Sharp
