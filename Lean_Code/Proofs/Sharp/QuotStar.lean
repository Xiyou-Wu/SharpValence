import Lean_Code.Proofs.Sharp.Star
import Lean_Code.Proofs.Sharp.Regular

/-! The projected Dirichlet star covers the target with a single
interior sheet. A projected vertex can only be hit by vertices. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane CFMPA.Sharp Real Set Filter Topology
open scoped Classical
variable {Γ Y : Type} [Group Γ] [MulAction Γ H] {o : H}
    (h : Action Γ) (p : XY → Y)
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    (a : Tiles Γ o)
include h group

theorem projected_cover (y : Y) (hz : ∃ z : H, p z.val = y) :
    ∃ i z, z ∈ (a.t i).points ∧ p z = y := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨g,hg⟩ := h.hits o z
  obtain ⟨i,hi⟩ := a.cover _ hg
  exact ⟨i,_,hi,((group _ _).mpr ⟨g,rfl⟩).symm⟩

theorem projected_sep (i j) (z w : XY) (hz : z ∈ interior (a.t i).points)
    (hw : w ∈ interior (a.t j).points) (he : p z = p w) : i = j ∧ z = w := by
  let u : H := ⟨z,(a.t i).positive (interior_subset hz)⟩
  let v : H := ⟨w,(a.t j).positive (interior_subset hw)⟩
  obtain ⟨g,hg⟩ := (group u v).mp he
  have H := (h.jump_iff g (a.inside i u (interior_subset hz))).mp
    (hg.symm ▸ a.inside j v (interior_subset hw))
  have h1 : g = 1 := by
    by_contra hn
    exact (a.strict i u hz g⁻¹ (inv_ne_one.mpr hn)).ne H.2
  rw [h1,one_smul] at hg
  have e : z = w := congrArg Subtype.val hg
  exact ⟨a.disjoint i j z hz (e.symm ▸ hw),e⟩

theorem projected_vertex (y : Y)
    (hy : ∃ u : H, (u = o ∨ vertex Γ o u) ∧ p u.val = y)
    (i) (z : XY) (hz : z ∈ (a.t i).points) (he : p z = y) :
    ∃ k, ((a.t i).vertex k).val = z := by
  let w : H := ⟨z,(a.t i).positive hz⟩
  have hw := a.inside i w hz
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨g,hg⟩ := (group u w).mp he.symm
  have hm : g • u ∈ cell Γ o := hg.symm ▸ hw
  have hh : w = o ∨ vertex Γ o w := by
    rcases hu with rfl|h'
    · have h1 : g = 1 := by
        by_contra hn
        have H := (h.jump_iff g (center_inCell h u).cell_mem).mp hm
        exact (center_inCell h u _ (inv_ne_one.mpr hn)).ne H.2
      rw [h1,one_smul] at hg
      exact .inl hg.symm
    · have hu' := h'
      obtain ⟨_,_,_,_,_,hf,_⟩ := hu'
      exact .inr (hg ▸ h.vertex_of_move g hf.1 hm h')
  obtain ⟨k,hk⟩ := a.occur i w hz hh
  exact ⟨k,congrArg Subtype.val hk⟩

theorem projected_charts (hs : ∀ y, ∃ z : H, p z.val = y) :
    ∃ l : Y → Edge Γ o, FaceCharts p a.t id l (fun _ => p) := by
  have hc (y) := projected_cover h p group a y (hs y)
  let hit (y : Y) (i : Edge Γ o) := ∃ z ∈ interior (a.t i).points, p z = y
  let l (y) := if H : ∃ i, hit y i then H.choose else (hc y).choose
  refine ⟨l,hc,?_,?_,fun _ _ _ => rfl⟩
  · intro i z hz
    have H : ∃ j, hit (p z) j := ⟨i,z,hz,rfl⟩
    rw [show l (p z) = H.choose from dif_pos H]
    obtain ⟨w,hw,he⟩ := H.choose_spec
    exact (projected_sep h p group a _ _ _ _ hw hz he).1
  · intro i z hz w hw he
    exact (projected_sep h p group a _ _ _ _ hz hw he).2

end CFMPA.Dir
