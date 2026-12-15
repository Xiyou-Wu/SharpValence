import Lean_Code.Foundations.Descent.BlockComparison

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization CFMP7.Kernel
noncomputable section

/-- All columns labelled by walls. No choice of a hyperboloid sheet,
topological embedding or range restriction is required here. -/
structure Tile {I : Type} (n : I → V4) where
  A : Realization.Gram
  F : Vec →ₗ[ℝ] V4
  label : Idx → I
  col : ∀ i, n (label i) = F (Pi.single i 1)
  gram : ∀ x y, lorentz (F x) (F y) = form A x y

namespace Tile
variable {I : Type} {n : I → V4} (t : Tile n)

theorem product (i j) : lorentz (n (t.label i)) (n (t.label j)) = t.A.g i j := by
  rw [t.col,t.col,t.gram]
  simp [form,row,Pi.single_apply,ite_mul]

theorem inj : Function.Injective t.label := by
  intro i j he
  by_contra ne
  have hh := t.product i j
  rw [he,t.product,t.A.diag] at hh
  linarith [t.A.off i j ne]

theorem cut (x : Vec) (i : Idx) : lorentz (n (t.label i)) (t.F x) = row t.A x i := by
  rw [t.col,t.gram]
  simp [form,Pi.single_apply,ite_mul]

theorem positive (hn : WallNormals n) (x : Piece t.A) :
    0 < t.F (Realization.normalize t.A x.val) 0 := by
  let z := t.F (Realization.normalize t.A x.val)
  let u := n (t.label 0) + n (t.label 1)
  have pu : 0 < u 0 := (hn.2 _ _ (t.inj.ne (by decide : (0:Idx) ≠ 1))).2
  have zz : lorentz z z = -1 := (t.gram _ _).trans (normalized_unit x.property)
  have uu : lorentz u u ≤ 0 := by
    unfold u
    rw [lorentz_add,lorentz_swap _ (_+_),lorentz_add,lorentz_swap (n _) (_+_),
      lorentz_add,t.product,t.product,t.product,t.product,t.A.diag,t.A.diag]
    linarith [t.A.off 0 1 (by decide),t.A.off 1 0 (by decide)]
  have uz : lorentz u z ≤ 0 := by
    have q (i) : lorentz (n (t.label i)) z ≤ 0 := by
      unfold z
      rw [t.cut,Realization.normalize,row_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (x.property.cut _)
    exact (lorentz_add _ _ _).trans_le (add_nonpos (q _) (q _))
  have eq : 2 * u 0 * z 0 * (-lorentz u z) + (z 0)^2 * lorentz u u - (u 0)^2 =
      (u 0*z 1-z 0*u 1)^2 + (u 0*z 2-z 0*u 2)^2 + (u 0*z 3-z 0*u 3)^2 := by
    unfold lorentz at *
    linear_combination -(u 0)^2 * zz
  have hp : 0 < 2 * u 0 * z 0 * (-lorentz u z) := by
    linarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z 0)) uu,sq_pos_of_pos pu,
      sq_nonneg (u 0*z 1-z 0*u 1),sq_nonneg (u 0*z 2-z 0*u 2),sq_nonneg (u 0*z 3-z 0*u 3)]
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hp (neg_nonneg.mpr uz)) (by positivity)

def point (hn : WallNormals n) (x : Piece t.A) : H :=
  ⟨t.F (Realization.normalize t.A x.val), (t.gram _ _).trans (normalized_unit x.property),
    t.positive hn x⟩

theorem dist_point (hn : WallNormals n) (x y : Piece t.A) :
    hypDist (t.point hn x) (t.point hn y) = Hyperbolic.distance t.A x.val y.val := by
  simp only [point,hypDist,t.gram,Hyperbolic.distance,distCosh]

theorem range_closed (hn : WallNormals n) : IsClosed (Set.range (t.point hn)) := by
  have hc : Continuous (t.point hn) :=
    (t.F.continuous_of_finiteDimensional.comp (Hyperbolic.continuous_normalize t.A)).subtype_mk _
  exact (isCompact_range hc).isClosed

private theorem expand (x : Vec) (v : V4) :
    lorentz (t.F x) v = ∑ i, x i * lorentz (n (t.label i)) v := by
  let f : V4 →ₗ[ℝ] ℝ := {
    toFun := fun u => lorentz u v
    map_add' := fun _ _ => lorentz_add _ _ _
    map_smul' := fun _ _ => lorentz_scale _ _ _ }
  have eq : x = ∑ i, x i • (Pi.single i (1:ℝ) : Vec) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change f (t.F x) = _
  conv_lhs => rw [eq,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,t.col]
  rfl

theorem strict (hn : WallNormals n) (x : Piece t.A) (i : I) (ne : ∀ j, t.label j ≠ i) :
    lorentz (t.point hn x).val (n i) < 0 := by
  let s := (Real.sqrt (-form t.A x.val x.val))⁻¹
  have ps : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (timelike x.property)))
  change lorentz (t.F (s • x.val)) (n i) < 0
  rw [map_smul,lorentz_scale,t.expand]
  apply mul_neg_of_pos_of_neg ps
  calc
    _ ≤ ∑ j, x.val j * (-1) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hn.2 _ _ (ne j)).1 (x.property.nonneg j))
    _ < 0 := by rw [← Finset.sum_mul,x.property.total];norm_num

theorem mem (hn : WallNormals n) (x : Piece t.A) : t.point hn x ∈ wallRegion n := by
  intro i
  by_cases h : ∃ j, t.label j = i
  · obtain ⟨j,rfl⟩ := h
    rw [lorentz_swap,point,t.cut,Realization.normalize,row_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (x.property.cut j)
  · push Not at h
    exact (t.strict hn x i h).le

theorem mem_plane (hn : WallNormals n) (x : Piece t.A) (i : I) :
    t.point hn x ∈ plane (n i) ↔ ∃ j, t.label j = i ∧ row t.A x.val j = 0 := by
  have he (j) : t.point hn x ∈ plane (n (t.label j)) ↔ row t.A x.val j = 0 := by
    change lorentz (t.point hn x).val _ = 0 ↔ _
    rw [lorentz_swap,point,t.cut,Realization.normalize,row_scale]
    simp [((inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (timelike x.property)))).ne')]
  constructor
  · intro h
    by_cases q : ∃ j, t.label j = i
    · obtain ⟨j,rfl⟩ := q
      exact ⟨j,rfl,(he j).mp h⟩
    · push Not at q
      exact ((t.strict hn x i q).ne h).elim
  · rintro ⟨j,rfl,h⟩
    exact (he j).mpr h

end Tile
end
end CFMP7.Descent.Rigidity
