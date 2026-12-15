import Lean_Code.Proofs.Global.SideRay

/-! R2 Lemma 7.2. Crossing the preceding boundary side carries the
outgoing ray to the incoming ray of the next oriented corner. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical

variable {X Y F : Type} {t : F → Triangle} {β : F → Plane → X}
    {f : X → Y} {label : X → F} {a : SideAtlas t β} {η : F → ℝ}
    (o : OrientedSides a η)

/-- The corner permutation of the oriented cell structure.
The order on a paired side comes from the common edge parameter. -/
def OrientedSides.Next (next : Equiv.Perm (Dart F)) :=
  ∀ j, ∃ b : Dart F, b.1 = j.1 ∧ (a.mate b).1 = (next j).1 ∧
    ((o.sign b < 0 ∧ (t j.1).vertex j.2 = a.atH b 0 ∧
      (t (next j).1).vertex (next j).2 = a.atH (a.mate b) 0) ∨
    (0 < o.sign b ∧ (t j.1).vertex j.2 = a.atH b 1 ∧
      (t (next j).1).vertex (next j).2 = a.atH (a.mate b) 1))

variable [TopologicalSpace Y] {p : Plane → Y}
    {next : Equiv.Perm (Dart F)}

theorem oriented_corner (hp : IsCoveringMap (fun x : H => p x.val))
    (h : FaceCharts p t f label β) (hs : ∀ i, η i = 1 ∨ η i = -1)
    (hn : o.Next next) (j : Dart F) :
    ∃ γ : Deck p, γ • (t j.1).vertex j.2 = (t (next j).1).vertex (next j).2 ∧
      ∃ x : H, ∃ s r : ℝ, 0<s ∧ 0<r ∧
        outward t η j = s • radial ((t j.1).vertex j.2) x ∧
        inward t η (next j) = r • radial ((t (next j).1).vertex (next j).2) (γ • x) := by
  obtain ⟨b,hb,hb',ho⟩ := hn j
  obtain ⟨γ,hγ⟩ := a.matching hp h b
  rcases ho with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · obtain ⟨s,hs',es⟩ := (o.start_at hs j b hb h1).1 h0
    obtain ⟨r,hr,er⟩ := (o.start_at hs (next j) (a.mate b) hb' h2).2 (by rw [o.reverse];linarith)
    exact ⟨γ,by rw [h1,h2,hγ],a.atH b 1,s,r,hs',hr,es,by rw [hγ]; exact er⟩
  obtain ⟨s,hs',es⟩ := (o.finish_at hs j b hb h1).1 h0
  obtain ⟨r,hr,er⟩ := (o.finish_at hs (next j) (a.mate b) hb' h2).2 (by rw [o.reverse];linarith)
  exact ⟨γ,by rw [h1,h2,hγ],a.atH b 0,s,r,hs',hr,es,by rw [hγ]; exact er⟩

end CFMPA.Sharp
