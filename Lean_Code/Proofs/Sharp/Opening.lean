import Lean_Code.Proofs.Sharp.Mate
import Lean_Code.Proofs.Local.Interiors

/-! R2 Lemma 7.2. One regular sheet implies openness in each triangle
interior and across both copies of every paired side, even in a folded
triangulation with repetitions. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Plane → Y} {t : F → Triangle} {f : X → Y} {label : X → F}
    {β : F → Plane → X}

theorem open_on_edges [Fintype F] (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (h : FaceCharts p t f label β) (hb : ∀ i, ContinuousOn (β i) (t i).points)
    (hm : PairedArcs t β)
    (hr : ∀ i, ∃ K : Set Plane, K.Finite ∧ ∀ z ∈ frontier (t i).points, z ∉ K →
      z ∈ closure (interior (t i).points) ∧ ExteriorConnected (t i).points z) :
    ∃ B : Set Y, B.Finite ∧ (Dense {y | ∃! x, f x = y} →
      ∀ x, f x ∉ B → ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)) := by
  obtain ⟨K,hK,hm⟩ := hm
  choose L hL hreg using hr
  let B := ⋃ i, p '' (K i ∪ L i)
  have ho (z) (hz : 0 < z.2) (U) (hu : U ∈ 𝓝 z) : p '' U ∈ 𝓝 (p z) := by
    obtain ⟨a,ha,ea⟩ := hp z hz
    rw [ea]
    exact a.image_mem_nhds ha hu
  refine ⟨B,finite_iUnion (fun i => ((hK i).union (hL i)).image _),?_⟩
  intro hd x hx U hu
  obtain ⟨i,z,hz,rfl⟩ := h.cover x
  rw [h.lift _ _ hz] at hx ⊢
  apply mem_of_superset (ho z ((t i).positive hz) {w | p w ∈ f '' U} ?_) (image_preimage_subset _ _)
  have hi : ∀ᶠ u in 𝓝 z, u ∈ (t i).points → β i u ∈ U :=
    eventually_nhdsWithin_iff.mp ((hb i z hz) hu)
  by_cases hint : z ∈ interior (t i).points
  · filter_upwards [mem_interior_iff_mem_nhds.mp hint,hi] with w hw hi
    exact ⟨β i w,hi hw,h.lift _ _ hw⟩
  have hf : z ∈ frontier (t i).points := ⟨subset_closure hz,hint⟩
  have hn : z ∉ K i ∪ L i := fun hz => hx (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)
  obtain ⟨j,w,hw,hne,eq,hiw,hwi⟩ := hm i z hf (fun h => hn (.inl h))
  have hw' := (t j).compact.isClosed.frontier_subset hw
  have he : p z = p w := by rw [← h.lift i z hz,← h.lift j w hw',eq]
  have hwL : w ∉ L j := fun hw => hx (mem_iUnion.mpr ⟨j,w,.inr hw,he.symm⟩)
  obtain ⟨e,hs,rfl,he'⟩ := change_lift hp ((t i).positive hz) ((t j).positive hw') he
  have hmatch := matching_iff hp h i j e he' z hs hf hw hiw hwi
  have hdis := disjoint_interiors h ho hd i j e he' z hs hne
  have hfill := fill_side (t i).compact.isClosed (hreg i z hf (fun h => hn (.inr h))).2
    e hs (hreg j _ hw hwL).1 hmatch hdis
  have hj : ∀ᶠ u in 𝓝 (e z), u ∈ (t j).points → β j u ∈ U :=
    eventually_nhdsWithin_iff.mp ((hb j _ hw') (eq ▸ hu))
  filter_upwards [hi,hfill,(e.continuousAt hs).eventually hj,e.open_source.mem_nhds hs]
    with a hi hf hj ha
  rcases hf with h1|h2
  · exact ⟨β i a,hi h1,h.lift _ _ h1⟩
  exact ⟨β j (e a),hj h2,(h.lift _ _ h2).trans (he' _ ha)⟩

end CFMPA.Sharp
