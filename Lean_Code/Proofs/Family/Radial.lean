import Lean_Code.Proofs.Family.LiftSystem

/-! Local radial distances on a locally finite wall tiling. -/
noncomputable section
namespace CFMPA.Family.Lift
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent CFMPA.Kojima Set
variable {T I J : Type} {P : Pairing T} {A : T → Realization.Gram}
  {n : I → V4} (hn : WallNormals n) (t : J → Tile n)

def here (j : J) (u : Piece (t j).A) : wallRegion n := ⟨_,(t j).mem hn u⟩

theorem eventually (de : Decomposes n hn t) (x : wallRegion n) (G : wallRegion n → Prop)
    (hj : ∀ j u, here hn t j u = x → ∀ᶠ v in 𝓝 u, G (here hn t j v)) :
    ∀ᶠ y in 𝓝 x, G y := by
  let S (j : J) := closure {u | ¬G (here hn t j u)}
  let W (j : J) := (t j).point hn '' S j
  have hc : IsClosed (⋃ j, W j) :=
    (de.finite.subset (fun j => image_subset_range _ (S j))).isClosed_iUnion fun j =>
      (isClosed_closure.isCompact.image (Development.continuous_tile hn j)).isClosed
  have hx : x.val ∉ ⋃ j, W j := by
    intro h
    obtain ⟨j,u,hu,e⟩ := mem_iUnion.mp h
    exact (mem_closure_iff_frequently.mp hu) ((hj j u (Subtype.ext e)).mono
      (fun a ha => show a ∉ {u | ¬G (here hn t j u)} from not_not.mpr ha))
  filter_upwards [(hc.isOpen_compl.preimage continuous_subtype_val).mem_nhds
    (show x ∈ Subtype.val ⁻¹' (⋃ j, W j)ᶜ from hx)] with y hy
  by_contra ng
  obtain ⟨j,u,e⟩ := de.cover y.val y.property
  have E : here hn t j u = y := Subtype.ext e
  apply hy
  exact mem_iUnion.mpr ⟨j,u,subset_closure (show ¬ G (here hn t j u) by rw [E]; exact ng),e⟩

theorem single (c : Compatible P A) (d : MetricSpace (Glued c)) (hd : LocalPieces c d)
    (s : T) (B : Realization.Gram) (he : B = A s) (f : Piece B → Glued c)
    (hf : ∀ (u : Piece B) (v : Piece (A s)), u.val = v.val → f u = point c s v) (u : Piece B) :
    letI := d
    ∀ᶠ v in 𝓝 u, Real.cosh (dist (f u) (f v)) = distCosh B u.val v.val := by
  subst B
  obtain ⟨U,ho,hu,h⟩ := hd s u
  filter_upwards [ho.mem_nhds hu] with v hv
  rw [hf u u rfl,hf v v rfl]
  exact h u hu v hv

theorem radial (c : Compatible P A) (d : MetricSpace (Glued c)) (hd : LocalPieces c d)
    (de : Decomposes n hn t) (base : J → T) (he : ∀ j, (t j).A = A (base j))
    (p : wallRegion n → Glued c) (hp : ∀ j (u : Piece (t j).A) (v : Piece (A (base j))),
      u.val = v.val → p (here hn t j u) = point c (base j) v) :
    letI := d
    ∀ x : wallRegion n, ∀ᶠ y in 𝓝 x,
      Real.cosh (dist (p x) (p y)) = -lorentz x.val.val y.val.val := by
  intro x
  apply eventually hn t de x
  intro j u e
  rw [← e]
  filter_upwards [single c d hd _ _ (he j) _ (hp j) u] with v hv
  exact hv.trans (congrArg Neg.neg ((t j).gram _ _).symm)

end CFMPA.Family.Lift
