import Lean_Code.Foundations.Descent.TileStar
import Lean_Code.Foundations.Descent.TileTransfer

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel Filter Topology
noncomputable section

variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem point_in_cone (F : V4 ≃ₗ[ℝ] Vec) {z : V4} (hz : ∀ i, 0 ≤ F z i)
    {p : V4 → Prop} (hp : ∀ᶠ u in 𝓝 z, p u) : ∃ u, p u ∧ ∀ i, 0 < F u i := by
  let f (s : ℝ) := z + s • F.symm (fun _ => 1)
  have hc : Continuous f := by unfold f;fun_prop
  have he : ∀ᶠ s in 𝓝 (0:ℝ), p (f s) :=
    (hc.tendsto 0).eventually (by simpa [f] using hp)
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ p (f s) :=
    Eventually.and self_mem_nhdsWithin (he.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,h⟩ := H.exists
  exact ⟨f s,h,fun i => by simpa [f] using add_pos_of_nonneg_of_pos (hz i) hs⟩

theorem SeparateTiles.open_closed (sep : SeparateTiles t) (ha : ∀ j, Ordinary (t j).A)
    {z : V4} {j k : J} (hj : ∀ i, 0 < (t j).coord (ha j) z i)
    (hk : ∀ i, 0 ≤ (t k).coord (ha k) z i) : j = k := by
  have h : ∀ᶠ u in 𝓝 z, ∀ i, 0 < (t j).coord (ha j) u i := by
    refine eventually_all.mpr fun i => ?_
    have co : Continuous (fun x => (t j).coord (ha j) x i) :=
      (continuous_apply i).comp ((t j).coord (ha j)).toLinearMap.continuous_of_finiteDimensional
    exact (co.tendsto z).eventually (eventually_gt_nhds (hj i))
  obtain ⟨u,h1,h2⟩ := point_in_cone _ hk h
  by_contra ne
  exact sep _ _ ne _ _ h1 h2 ((((t j).basis (ha j)).apply_symm_apply _).trans
    (((t k).basis (ha k)).apply_symm_apply u).symm)

theorem propagate (ac : Across t ha) (sep : SeparateTiles t)
    (hn : WallNormals n) (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    {z : H} (hz : z ∈ wallRegion n) (C : Set J)
    (ne : C.Nonempty)
    (mem : ∀ j ∈ C, z ∈ Set.range ((t j).point hn))
    (step : ∀ j ∈ C, ∀ i, (t j).coord (ha j) z.val i = 0 →
      ∀ (k : J) (σ : Equiv.Perm Idx), (∀ l, l ≠ i → (t k).label (σ l) = (t j).label l) → k ∈ C)
    (j : J) (hj : z ∈ Set.range ((t j).point hn)) : j ∈ C := by
  have fin : C.Finite := (lf.point_finite z).subset fun k hk => mem k hk
  have hm (k) (hk : k ∈ C) := ((t k).mem_range (ha k) hn hz).mp (mem k hk)
  have H := fill_star ac z.val C fin ne hm step
  obtain ⟨u,⟨k,hk,h⟩,hu⟩ := point_in_cone _ (((t j).mem_range (ha j) hn hz).mp hj) H
  exact (sep.open_closed ha hu h).symm ▸ hk

theorem point_transfer (ac : Across t ha) (sep : SeparateTiles t)
    (hn : WallNormals n) (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    (d : J → Tile n) (q : Equiv.Perm I)
    (hq : ∀ j i, (d j).label i = q ((t j).label i)) (j k : J)
    (x : Piece (t j).A) (y : Piece (t k).A)
    (e : (t j).point hn x = (t k).point hn y) :
    (d j).point hn (blockHomeomorph (t j).A (d j).A x) =
    (d k).point hn (blockHomeomorph (t k).A (d k).A y) := by
  let z := (t j).point hn x
  let w := (d j).point hn (blockHomeomorph (t j).A (d j).A x)
  let C := {m : J | ∃ u : Piece (t m).A, (t m).point hn u = z ∧
    (d m).point hn (blockHomeomorph (t m).A (d m).A u) = w}
  have step : ∀ m ∈ C, ∀ i, (t m).coord (ha m) z.val i = 0 →
      ∀ (r : J) (σ : Equiv.Perm Idx), (∀ l, l ≠ i → (t r).label (σ l) = (t m).label l) → r ∈ C := by
    rintro m ⟨u,hu,hw⟩ i hi r σ hs
    rw [← hu,Tile.coord_point] at hi
    have hu' : u.val i = 0 := (mul_eq_zero.mp hi).resolve_left (Frame.scale_pos u.property).ne'
    have h' (l) (hl : l ≠ i) : (d r).label (σ l) = (d m).label l := by
      rw [hq,hq,hs l hl]
    obtain ⟨v,hv,hv'⟩ := Tile.transfer hn hs h' u hu'
    exact ⟨v,hv.trans hu,hv'.trans hw⟩
  have hk : k ∈ C := propagate ac sep hn lf ((t j).mem hn x) C ⟨j,x,rfl,rfl⟩
    (fun m h => by obtain ⟨u,hu,_⟩ := h;exact ⟨u,hu⟩) step k ⟨y,e.symm⟩
  obtain ⟨v,hv,hw⟩ := hk
  have eq := (t k).point_injective (ha k) hn (hv.trans e)
  subst v
  exact hw.symm

end
end CFMP7.Descent.Rigidity
