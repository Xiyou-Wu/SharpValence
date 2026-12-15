import Lean_Code.Foundations.Descent.TileCover
import Lean_Code.Foundations.Geometry.Rays

/-! R2 §4. In a locally finite complete development no nonzero vector
in a closed face cone disjoint from the two poles lies on the polar axis.
We work before normalization, so the argument also applies outside K. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open scoped Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b : W}

def star (t : J → Tile n) (a b : W) : Set J :=
  {j | a ∈ Set.range (t j).label ∧ b ∈ Set.range (t j).label}

theorem axis_coordinates (ha : ∀ j, Ordinary (t j).A) {j : J}
    {i k : Idx} (hi : (t j).label i = a) (hk : (t j).label k = b)
    (u v : ℝ) (l : Idx) :
    (t j).coord (ha j) (u • n a + v • n b) l =
      (if l = i then u else 0) + (if l = k then v else 0) := by
  rw [← hi,← hk,map_add,map_smul,map_smul,Tile.coord_col,Tile.coord_col]
  simp [Pi.single_apply,mul_ite]

theorem finite_star (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    (hab : a ≠ b) (ne : (star t a b).Nonempty) : (star t a b).Finite := by
  obtain ⟨j,⟨i,hi⟩,⟨k,hk⟩⟩ := ne
  have diff : i ≠ k := fun he => hab (hi.symm.trans ((congrArg (t j).label he).trans hk))
  let p : Piece (t j).A := ⟨_,(corner_mem _ diff).1⟩
  let z := (t j).point hn p
  let u := Realization.normalize (t j).A p.val i
  let v := Realization.normalize (t j).A p.val k
  have hz : z.val = u • n a + v • n b := by
    change (t j).F (Realization.normalize _ _) = _
    rw [Tile.expansion]
    have eq (l : Idx) : Realization.normalize (t j).A p.val l = (if l = i then u else 0) +
        (if l = k then v else 0) := by
      by_cases h : l = i
      · simp [h,diff,u]
      by_cases h' : l = k
      · simp [h',diff.symm,v]
      simp [p,Realization.normalize,corner,scale,ray,h,h']
    simp only [eq,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib]
    simp [hi,hk]
  have hu : 0 ≤ u := mul_nonneg (Frame.scale_pos p.property).le (p.property.nonneg _)
  have hv : 0 ≤ v := mul_nonneg (Frame.scale_pos p.property).le (p.property.nonneg _)
  apply (lf.point_finite z).subset
  rintro r ⟨⟨l,hl⟩,⟨m,hm⟩⟩
  apply ((t r).mem_range (ha r) hn ((t j).mem hn p)).mpr
  intro o
  change 0 ≤ (t r).coord (ha r) z.val o
  rw [hz,axis_coordinates ha hl hm]
  split_ifs <;> positivity

theorem in_star (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    (sep : SeparateTiles t) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    (hab : a ≠ b) (ne : (star t a b).Nonempty)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (k : J)
    (nonneg : ∀ i, 0 ≤ (t k).coord (ha k) (u • n a + v • n b) i) : k ∈ star t a b := by
  let z := u • n a + v • n b
  have mem : ∀ j ∈ star t a b, ∀ i, 0 ≤ (t j).coord (ha j) z i := by
    rintro j ⟨⟨l,hl⟩,⟨m,hm⟩⟩ i
    unfold z; rw [axis_coordinates ha hl hm]
    split_ifs <;> positivity
  have hh : ∀ᶠ w in 𝓝 z, ∃ j ∈ star t a b, ∀ i, 0 ≤ (t j).coord (ha j) w i := by
    refine fill_star ac z _ (finite_star hn ha lf hab ne) ne mem ?_
    rintro j ⟨⟨l,hl⟩,⟨m,hm⟩⟩ i hi r σ share
    unfold z at hi
    rw [axis_coordinates ha hl hm] at hi
    have h1 : l ≠ i := by rintro rfl; split_ifs at hi <;> first | contradiction | linarith
    have h2 : m ≠ i := by rintro rfl; split_ifs at hi <;> first | contradiction | linarith
    exact ⟨⟨_,(share l h1).trans hl⟩,⟨_,(share m h2).trans hm⟩⟩
  obtain ⟨w,⟨j,hj,h⟩,h'⟩ := point_in_cone _ nonneg hh
  exact (sep.open_closed ha h' h).symm ▸ hj

end CFMPA.Quant.Axis
