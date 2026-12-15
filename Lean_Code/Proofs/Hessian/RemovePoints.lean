import Lean_Code.Proofs.Hessian.Surface

/-! A finite collection of punctures cannot separate a connected surface. -/
noncomputable section
namespace CFMPA.Sharp
open Set Filter Topology
variable {Y : Type} [TopologicalSpace Y] [T1Space Y]

theorem SurfaceAtlas.remove [PreconnectedSpace Y] (a : SurfaceAtlas Y)
    {B : Set Y} (hb : B.Finite) : IsPreconnected Bᶜ := by
  have nh (x : Y) : (B \ {x})ᶜ ∈ 𝓝 x :=
    (hb.diff.isClosed.isOpen_compl).mem_nhds (fun h => h.2 rfl)
  have hd : (univ : Set Y) ⊆ closure Bᶜ := by
    intro x _
    rw [mem_closure_iff_nhds]
    intro U hu
    obtain ⟨z,⟨hz,hz'⟩,hne⟩ := a.no_isolated x _ (inter_mem hu (nh x))
    exact ⟨z,hz,fun h => hz' ⟨h,hne⟩⟩
  intro u v hu hv hc h₁ h₂
  have hcov : univ ⊆ closure (Bᶜ ∩ u) ∪ closure (Bᶜ ∩ v) := by
    rw [← closure_union,← inter_union_distrib_left]
    exact hd.trans (closure_mono (subset_inter (Subset.refl _) hc))
  obtain ⟨x,_,hx,hy⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hcov
    (by simpa using h₁.mono (subset_closure (s := Bᶜ ∩ u)))
    (by simpa using h₂.mono (subset_closure (s := Bᶜ ∩ v)))
  by_cases he : x ∈ B
  · obtain ⟨W,hw,hs,hp⟩ := a.punctured x _ (nh x)
    have hW : W \ {x} ⊆ Bᶜ := fun _ h h' => hs h.1 ⟨h',h.2⟩
    obtain ⟨y,hwy,hby,huy⟩ := mem_closure_iff_nhds.mp hx W hw
    obtain ⟨z,hwz,hbz,hvz⟩ := mem_closure_iff_nhds.mp hy W hw
    obtain ⟨w,hh,hh'⟩ := hp u v hu hv (hW.trans hc)
      ⟨y,⟨hwy,by rintro (rfl : y = x); exact hby he⟩,huy⟩
      ⟨z,⟨hwz,by rintro (rfl : z = x); exact hbz he⟩,hvz⟩
    exact ⟨w,hW hh,hh'⟩
  rcases hc he with h|h
  · obtain ⟨y,h₁,h₂⟩ := mem_closure_iff_nhds.mp hy u (hu.mem_nhds h)
    exact ⟨y,h₂.1,h₁,h₂.2⟩
  obtain ⟨y,h₁,h₂⟩ := mem_closure_iff_nhds.mp hx v (hv.mem_nhds h)
  exact ⟨y,h₂.1,h₂.2,h₁⟩

end CFMPA.Sharp
