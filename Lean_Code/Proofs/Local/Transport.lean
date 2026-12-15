import Lean_Code.Proofs.Local.WallIso

/-! R2 §12. Transport of cells under a Lorentz extension of a lifted
wall-region isometry. The wall labels and the tetrahedra are recovered
from the metric, without a cell-preservation premise. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
variable {W U : Type} {n : W → V4} {m : U → V4}

theorem wall_map (hn : WallNormals n) (hm : WallNormals m) (b : Tile m)
    (g : wallRegion n ≃ₜ wallRegion m) (L : V4 ≃ₗ[ℝ] V4)
    (hL : ∀ x y, lorentz (L x) (L y) = lorentz x y)
    (he : ∀ x, L (vec x) = vec (g x)) (i : W) :
    L (n i) ∈ Set.range m := by
  obtain ⟨x,hx⟩ := plane_point (hn.1 i)
  let a : wallRegion n := ⟨x,hn.boundary.2 i hx⟩
  apply wall_characterization hm b _ ((hL _ _).trans (hn.1 i)) _ (g a)
  · rw [← he,hL]; exact hx
  · intro y
    obtain ⟨y,rfl⟩ := g.surjective y
    rw [← he,hL]
    exact y.property i

theorem hull_map (L : V4 ≃ₗ[ℝ] V4) (h : ∀ i, L (n i) ∈ Set.range m) :
    MapsTo L (hull n) (hull m) := by
  have H : Set.range n ⊆ L ⁻¹' hull m := by
    rintro z ⟨i,rfl⟩
    exact subset_closedConvexHull (h i)
  exact closedConvexHull_min H (convex_closedConvexHull.linear_preimage L.toLinearMap)
    (isClosed_closedConvexHull.preimage L.toLinearMap.continuous_of_finiteDimensional)

theorem transport_pole {J K : Type} {t : J → Tile n} {s : K → Tile m}
    {hn : WallNormals n} {hm : WallNormals m}
    (dt : Decomposes n hn t) (ds : Decomposes m hm s)
    (g : wallRegion n ≃ₜ wallRegion m) (L : V4 ≃ₗ[ℝ] V4)
    (hL : ∀ x y, lorentz (L x) (L y) = lorentz x y)
    (he : ∀ x, L (vec x) = vec (g x)) (j : J) :
    ∃ (k : K) (σ : Equiv.Perm Idx), ∀ i, L (n ((t j).label i)) = m ((s k).label (σ i)) := by
  obtain ⟨f,hf,hs,x,hx,hi⟩ := (dt.facets _).mpr ⟨j,rfl⟩
  let y := g ⟨x,hx⟩
  obtain ⟨k,u,hu⟩ := ds.cover _ y.property
  obtain ⟨q,_,hq,eq,ex⟩ := ds.exposed k
  let F := f.comp L.symm.toLinearMap
  have fw := wall_map hn hm (s k) g L hL he
  have bw := wall_map hm hn (t j) g.symm L.symm (fun x y => by
    rw [← hL (L.symm x),L.apply_symm_apply,L.apply_symm_apply]) (fun x => by
      apply L.injective; rw [L.apply_symm_apply,he,g.apply_symm_apply])
  have low : Lower m F := lower_of_support fun i =>
    hf _ (subset_closedConvexHull (bw i))
  have inner : vec y ∈ interior (cone (face m F)) := by
    rw [hs] at hi
    let B := L.toContinuousLinearEquiv.toHomeomorph
    have H : B '' cone (face n f) ⊆ cone (face m F) := by
      rintro _ ⟨z,⟨c,hc,hz,fe⟩,rfl⟩
      change ∃ r : ℝ, 0 < r ∧ r • L z ∈ face m F
      refine ⟨c,hc,?_⟩
      rw [← map_smul]
      exact ⟨hull_map L fw hz,by change f (L.symm (L _)) = _; rwa [L.symm_apply_apply]⟩
    apply interior_mono H
    rw [← B.image_interior]
    exact ⟨x.val,hi,he ⟨x,hx⟩⟩
  have hit : vec y ∈ cone (face m (height q)) := by
    rw [← eq]
    exact (ds.projections k _ y.property).mpr ⟨u,hu⟩
  have same := same_face low hq inner hit
  have choose_label (i : Idx) : ∃ l, L (n ((t j).label i)) = m ((s k).label l) := by
    obtain ⟨w,hw⟩ := fw ((t j).label i)
    have src : n ((t j).label i) ∈ cell (t j) := by
      refine ⟨Pi.single i 1,⟨?_,?_⟩,((t j).col i).symm⟩
      · intro l
        simp only [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
    rw [hs] at src
    have e : height q (m w) = 1 := by
      rw [← same,hw]
      change f (L.symm (L _)) = _
      rw [L.symm_apply_apply]
      exact src.2
    obtain ⟨l,rfl⟩ := (ex w).mp e
    exact ⟨l,hw.symm⟩
  choose σ hσ using choose_label
  have inj : Function.Injective σ := by
    intro i i' eq'
    have hh := hσ i
    rw [eq',← hσ] at hh
    apply (t j).inj
    by_contra h
    have lo := (hn.2 _ _ h).1
    rw [L.injective hh,hn.1] at lo
    norm_num at lo
  exact ⟨k,Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩,hσ⟩

theorem transport_point {a : Tile n} {b : Tile m} {hn : WallNormals n} {hm : WallNormals m}
    {L : V4 ≃ₗ[ℝ] V4} {σ : Equiv.Perm Idx}
    (hL : ∀ x y, lorentz (L x) (L y) = lorentz x y)
    (he : ∀ i, L (n (a.label i)) = m (b.label (σ i))) (u : Piece a.A) :
    ∃ v : Piece b.A, v.val = move σ u.val ∧ L (a.point hn u).val = (b.point hm v).val := by
  have lin (z : Vec) : L (a.F z) = b.F (move σ z) := by
    rw [a.expansion,b.expansion,map_sum,← Equiv.sum_comp σ (fun j => move σ z j • m (b.label j))]
    simp only [map_smul,he,move_at]
  have block : Block b.A (move σ u.val) := by
    refine ⟨fun _ => u.property.nonneg _,?_,?_⟩
    · rw [← Equiv.sum_comp σ]
      simp only [move_at,u.property.total]
    · intro i
      obtain ⟨i,rfl⟩ := σ.surjective i
      rw [← b.cut,← lin,← he,hL,a.cut]
      exact u.property.cut _
  refine ⟨⟨_,block⟩,rfl,?_⟩
  have ee : form b.A (move σ u.val) (move σ u.val) = form a.A u.val u.val := by
    rw [← b.gram,← lin,hL,a.gram]
  change L (a.F (Realization.normalize a.A u.val)) = b.F (Realization.normalize b.A (move σ u.val))
  rw [lin,Realization.normalize,Realization.normalize,ee]
  rfl

end CFMPA.Kojima
