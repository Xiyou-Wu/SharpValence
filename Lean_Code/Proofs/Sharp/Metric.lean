import Lean_Code.Proofs.Sharp.DirSurface
import Lean_Code.Proofs.Local.DirMeasure
import Lean_Code.Proofs.Global.OrientedSides

/-! R2 Lemma 7.2. A closed hyperbolic target presented by its upper
half-plane universal covering with the local cosh distance formula. No
target measure, target triangulation or Gauss–Bonnet formula is supplied. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]

theorem surface_metric (p : Plane → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (direct : ∀ γ : Deck p, ∀ z : H, 0 < (frame γ z).det)
    (o : H) (hX : SurfaceAtlas X) (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (next : Equiv.Perm (Dart F))
    (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (ha : TangentAtlas t next (fun g => (η g : ℝ)))
    (label : X → F) (β : F → Plane → X) (h : FaceCharts p t f label β)
    (hb : ∀ i, ContinuousOn (β i) (t i).points) (a : SideAtlas t β)
    (ho : OrientedSides a (fun g => (η g : ℝ))) :
    SectorConclusion t η next a p o f label := by
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let act := deck_action p hp D' hd
  obtain ⟨μ,hμ,hm⟩ := dir_measure act p hp (cover_surjective p hp) (deck_group p hp)
  have he (g) : (η g : ℝ) = 1 ∨ (η g : ℝ) = -1 := by
    rcases hs g with e|e <;> simp [e]
  exact dir_surface μ p hp hm D' hd o hX f hf t next η hs ha label β h hb a
    (oriented_sided hp h act direct he ho)

theorem euler_center (p : Plane → Y) (hp : IsCoveringMap (fun x : H => p x.val))
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (o q : H) : surfaceEuler p o = surfaceEuler p q := by
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let act := deck_action p hp D' hd
  obtain ⟨μ,hμ,hm⟩ := dir_measure act p hp (cover_surjective p hp) (deck_group p hp)
  exact euler_independent act o p hp (cover_surjective p hp) (deck_group p hp) μ hm.local_area q

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [CompactSpace Y] [Fintype F] in
theorem label_exists (p : Plane → Y) (f : X → Y) (t : F → Triangle)
    (β : F → Plane → X) (cover : ∀ x, ∃ i z, z ∈ (t i).points ∧ β i z = x)
    (inside : ∀ i j z w, z ∈ interior (t i).points → w ∈ interior (t j).points →
      β i z = β j w → i = j ∧ z = w)
    (lift : ∀ i z, z ∈ (t i).points → f (β i z) = p z) :
    ∃ label, FaceCharts p t f label β := by
  let hit (x : X) (i : F) := ∃ z ∈ interior (t i).points, β i z = x
  let l (x) := if H : ∃ i, hit x i then H.choose else (cover x).choose
  refine ⟨l,cover,?_,?_,lift⟩
  · intro i z hz
    have H : ∃ j, hit (β i z) j := ⟨i,z,hz,rfl⟩
    rw [show l (β i z) = H.choose from dif_pos H]
    obtain ⟨w,hw,he⟩ := H.choose_spec
    exact (inside _ _ _ _ hw hz he).1
  · intro i z hz w hw he
    exact (inside _ _ _ _ hz hw he).2

end CFMPA.Sharp
