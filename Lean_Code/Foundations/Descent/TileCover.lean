import Lean_Code.Foundations.Descent.TilePropagate

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel Filter Topology
noncomputable section

variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem cover_tiles [Nonempty J] (ac : Across t ha)
    (hn : WallNormals n) (lf : LocallyFinite (fun j => Set.range ((t j).point hn))) :
    ∀ y ∈ wallRegion n, ∃ j x, (t j).point hn x = y := by
  let S := ⋃ j, Set.range ((t j).point hn)
  have shut : IsClosed S := lf.isClosed_iUnion (fun j => (t j).range_closed hn)
  have fill (z : H) (hz : z ∈ wallRegion n) (hs : z ∈ S) :
      ∀ᶠ u in 𝓝 z, u ∈ wallRegion n → u ∈ S := by
    let C := {j | z ∈ Set.range ((t j).point hn)}
    have step : ∀ j ∈ C, ∀ i, (t j).coord (ha j) z.val i = 0 →
        ∀ (k : J) (σ : Equiv.Perm Idx), (∀ l, l ≠ i → (t k).label (σ l) = (t j).label l) → k ∈ C := by
      rintro j ⟨x,hx⟩ i hi k σ he
      rw [← hx,Tile.coord_point] at hi
      have hx' : x.val i = 0 := (mul_eq_zero.mp hi).resolve_left (Frame.scale_pos x.property).ne'
      obtain ⟨y,hy,_⟩ := Tile.transfer hn he he x hx'
      exact ⟨y,hy.trans hx⟩
    have H := fill_star ac z.val C (lf.point_finite z) (Set.mem_iUnion.mp hs)
      (fun j h => ((t j).mem_range (ha j) hn hz).mp h) step
    filter_upwards [(continuous_subtype_val.tendsto z).eventually H] with u hu
    intro hu'
    obtain ⟨j,_,hj⟩ := hu
    exact Set.mem_iUnion.mpr ⟨j,((t j).mem_range (ha j) hn hu').mpr hj⟩
  let j := Classical.arbitrary J
  let p : Piece (t j).A := ⟨_,(corner_mem _ (by decide : (0:Idx) ≠ 1)).1⟩
  let x := (t j).point hn p
  have hx : x ∈ S := Set.mem_iUnion.mpr ⟨j,p,rfl⟩
  intro y hy
  by_cases ne : x = y
  · exact ⟨j,p,ne⟩
  obtain ⟨γ,h0,h1,hγ,distγ⟩ := wall_geodesic ((t j).mem hn p) hy ne
  have iso : Isometry (identifyH ∘ γ) := isometry_iff_dist_eq.mpr
    (fun s t => (distγ _ _).trans (Real.dist_eq _ _).symm)
  have hc : Continuous γ := model_inverse.comp iso.continuous
  let D := hypDist x y
  have sub : Set.Icc (0:ℝ) D ⊆ γ ⁻¹' S := by
    apply ((shut.preimage hc).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (show (0:ℝ) ∈ γ ⁻¹' S from by change γ 0 ∈ S; rwa [h0])
    rintro u ⟨hu,hl,hr⟩
    have hm := (hc.tendsto u).eventually (fill _ (hγ u ⟨hl,hr.le⟩) hu)
    have h : ∀ᶠ s in 𝓝[>] u, u < s ∧ s < D ∧ (γ s ∈ wallRegion n → γ s ∈ S) :=
      Eventually.and self_mem_nhdsWithin
        (((eventually_lt_nhds hr).and hm).filter_mono nhdsWithin_le_nhds)
    filter_upwards [h] with s hs
    exact hs.2.2 (hγ s ⟨hl.trans hs.1.le,hs.2.1.le⟩)
  have h : γ (hypDist x y) ∈ S := sub (Set.right_mem_Icc.mpr (hyp_distance _ _).1)
  rw [h1] at h
  exact Set.mem_iUnion.mp h

theorem Tiling.preserves_of_paired (d : Tiling n J) (p : Equiv.Perm J) (q : Equiv.Perm I)
    (ha : ∀ j, Ordinary (d.tile j).A)
    (pair : PairedTiles d.tile) (sep : SeparateTiles d.tile)
    (lf : LocallyFinite (fun j => Set.range (d.src j)))
    (hq : ∀ j i, (d.tile (p j)).label i = q ((d.tile j).label i)) :
    d.Preserves p := by
  have ac := across_of_paired ha pair sep
  intro j k x y
  constructor
  · exact point_transfer ac sep d.normals lf (d.tile ∘ p) q hq j k x y
  intro he
  let a := d.move p j x
  let b := d.move p k y
  have hq' (j i) : (d.tile (p.symm j)).label i = q.symm ((d.tile j).label i) := by
    rw [Equiv.eq_symm_apply,← hq,Equiv.apply_symm_apply]
  have h := point_transfer ac sep d.normals lf (d.tile ∘ p.symm) q.symm hq' (p j) (p k) a b he
  let back (j : J) (x : Piece (d.tile j).A) (k : J) :=
    d.src k (blockHomeomorph (d.tile j).A (d.tile k).A x)
  change back (p j) a (p.symm (p j)) = back (p k) b (p.symm (p k)) at h
  rw [p.symm_apply_apply,p.symm_apply_apply] at h
  change d.src j ((d.move p j).symm (d.move p j x)) =
    d.src k ((d.move p k).symm (d.move p k y)) at h
  simpa only [Homeomorph.symm_apply_apply] using h

end
end CFMP7.Descent.Rigidity
