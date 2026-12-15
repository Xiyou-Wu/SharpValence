import Lean_Code.Proofs.Sharp.Incidence

/-! R2 Lemma 7.2. At an edge, opposite orientations put two local
triangles on the same side of the projected arc, while equal orientations
put them on opposite sides. The half-weight assigned to each boundary
point allows arbitrary crossings of projected edges. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X Y F : Type} [TopologicalSpace Y] {p : Plane → Y} {t : F → Triangle}
    {f : X → Y} {label : X → F} {β : F → Plane → X}

/-- Geometric convention for the local orientation signs at a side.
Only points in the two local charts away from the boundary are compared. -/
def Sided (p : Plane → Y) (a : SideAtlas t β) (η : F → ℝ) :=
  ∀ (j : Dart F) (u : I), u ≠ 0 → u ≠ 1 →
    ∃ U ∈ 𝓝 (a.edge j u), ∃ V ∈ 𝓝 (a.edge (a.mate j) u),
      ∀ z ∈ U, ∀ w ∈ V, p z = p w →
        z ∉ frontier (t j.1).points → w ∉ frontier (t (a.mate j).1).points →
          ((z ∈ (t j.1).points ↔ w ∈ (t (a.mate j).1).points) ↔
            η (a.mate j).1 = -η j.1)

variable (s : Branches p) (η : F → ℝ) {y : Y}

def crossing (b : Y) (z : SheetAt t p y) :=
  η z.1 * (if s.sectionAt z.2.val b ∈ (t z.1).points then (1:ℝ) else 0)

def central (z : SheetAt t p y) :=
  if z.2.val ∈ frontier (t z.1).points then η z.1 / 2 else η z.1

theorem interior_crossing (z : SheetAt t p y)
    (hz : z.2.val ∉ frontier (t z.1).points) :
    ∀ᶠ b in 𝓝 y, crossing s η b z = central η z := by
  have H : z.2.val ∈ interior (t z.1).points := by
    by_contra hn
    exact hz ⟨subset_closure z.2.property.1,hn⟩
  have hp := (t _).positive z.2.property.1
  have hc := (s.cont _ hp) (isOpen_interior.mem_nhds
    (show s.sectionAt z.2.val (p z.2.val) ∈ interior (t z.1).points by
       rw [s.value _ hp]; exact H))
  rw [show p z.2.val = y from z.2.property.2] at hc
  filter_upwards [hc] with b hb
  have hi : s.sectionAt z.2.val b ∈ (t z.1).points := interior_subset hb
  simp [crossing,central,hz,hi]

private theorem balance_pair (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (he : (P ↔ Q) ↔ b = -a) :
    a * (if P then (1:ℝ) else 0) + b * (if Q then (1:ℝ) else 0) = a / 2 + b / 2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    split_ifs with hp hq <;> norm_num [*] at *

omit [TopologicalSpace Y] in
theorem inc_central (a : SideAtlas t β) (z : Incidence p a y) :
    central η (atInc a z) = η z.val.1.1 / 2 := by
  apply if_pos
  exact (a.sides _ _).mpr ⟨z.val.1.2,z.val.2,rfl⟩

theorem crossing_pair (h : FaceCharts p t f label β) (a : SideAtlas t β)
    (hs : ∀ i, η i = 1 ∨ η i = -1) (hd : Sided p a η)
    (hy : y ∉ vertexImages p a) (z : Incidence p a y) :
    ∀ᶠ b in 𝓝 y, RegularValue p t b →
      crossing s η b (atInc a z) + crossing s η b (atInc a (incSwap h a y z)) =
        central η (atInc a z) + central η (atInc a (incSwap h a y z)) := by
  have h0 : z.val.2 ≠ 0 := fun e => hy (.inl ⟨z.val.1,by rw [← e]; exact z.property⟩)
  have h1 : z.val.2 ≠ 1 := fun e => hy (.inr ⟨z.val.1,by rw [← e]; exact z.property⟩)
  obtain ⟨U,hu,V,hv,hg⟩ := hd _ _ h0 h1
  let z' := incSwap h a y z
  have H (w : Incidence p a y) (W) (hw : W ∈ 𝓝 (a.edge w.val.1 w.val.2)) :
      ∀ᶠ b in 𝓝 y, s.sectionAt (atInc a w).2.val b ∈ W ∧
        p (s.sectionAt (atInc a w).2.val b) = b := by
    have H := (t _).positive (atInc a w).2.property.1
    have hc := s.cont _ H
    have hr := s.right _ H
    rw [show p (atInc a w).2.val = y from w.property] at hr
    have hl := hc (show W ∈ 𝓝 (s.sectionAt (atInc a w).2.val (p (atInc a w).2.val)) by
      rw [s.value _ H]; exact hw)
    rw [show p (atInc a w).2.val = y from w.property] at hl
    exact inter_mem hl hr
  filter_upwards [H z U hu,H z' V hv] with b hz hw
  intro hb
  rw [inc_central,inc_central]
  apply balance_pair _ _ _ _ (hs _) (hs _)
  exact hg _ hz.1 _ hw.1 (hz.2.trans hw.2.symm)
    (fun hf => hb _ ⟨_,hf,hz.2⟩) (fun hf => hb _ ⟨_,hf,hw.2⟩)

end CFMPA.Sharp
