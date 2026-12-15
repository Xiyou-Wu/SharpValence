import Lean_Code.Proofs.Global.Bent
/-! R2 §4. Uniformly bounded homotopy from arbitrary marked edge arcs
to their common perpendicular. The bound is independent of the window. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology CFMPA.Sharp
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def tube (O : Set H) (R : ℝ) : Set H :=
  {y | ∃ x ∈ O, -lorentz x.val y.val ≤ R}

theorem arc_bound (s : I) {u x y : H} {R : ℝ}
    (hx : -lorentz u.val x.val ≤ R) (hy : -lorentz u.val y.val ≤ R) :
    -lorentz u.val (arc s x y).val ≤ R := by
  have hn : 1 ≤ -lorentz (CFMPA.Descent.Marking.chord s x y) (CFMPA.Descent.Marking.chord s x y) := by
    unfold CFMPA.Descent.Marking.chord
    rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap y.val (_+_),
      lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
      lorentz_swap y.val x.val,x.property.1,y.property.1]
    nlinarith only [mul_le_mul_of_nonneg_left (product_one x y)
      (mul_nonneg (sub_nonneg.mpr s.property.2) s.property.1)]
  have hi := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn)
  have hc : -lorentz (CFMPA.Descent.Marking.chord s x y) u.val ≤ R := by
    rw [CFMPA.Descent.Marking.chord,lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val,lorentz_swap y.val]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr s.property.2),
      mul_le_mul_of_nonneg_left hy s.property.1]
  rw [lorentz_swap]
  change -lorentz (CFMP7.Descent.Rigidity.normalize (CFMPA.Descent.Marking.chord s x y)) u.val ≤ R
  rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale,← mul_neg]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
    (mul_le_of_le_one_left (by linarith [product_one u x]) hi)

theorem clear_tube (p : Poles n a b) (g : Tiled t a b) {o : H} (ho : p.Inside o)
    (D : ℕ → Set J) (seen : ∀ j, ∀ᶠ k in atTop, j ∈ D k) (R : ℝ) :
    ∀ᶠ k in atTop, p.Clear (tube (p.outer t g.hn (D k)) R) o := by
  apply p.clear_eventually g.hn ho
  intro C hc
  obtain ⟨M,hM⟩ := hc.bddAbove_image (show Continuous (fun x : H => x.val 0) from (continuous_apply _).comp continuous_subtype_val).continuousOn
  have hv : Continuous (fun x : H => p.M⁻¹.mulVec x.val) :=
    (p.M⁻¹).mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hK := closed_H.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((compact_height (2*M*R)).image hv)
  have ht := g.lf.finite_nonempty_inter_compact hK
  letI := ht.fintype
  filter_upwards [eventually_all.mpr (fun j : ↥ht.toFinset => seen j.val)] with k hk
  apply Set.disjoint_left.mpr
  rintro y ⟨hy,_⟩ ⟨x,⟨j,hj,z,rfl⟩,hx⟩
  apply hj (hk ⟨j,ht.mem_toFinset.mpr ?_⟩)
  let x := (p.aligned_tile (t j)).point (p.aligned_hn g.hn) z
  have hxy := (height_cosh hyp_distance x y).1
  rw [(hyp_distance _ _).2] at hxy
  have hh : x.val 0 ≤ 2*M*R := hxy.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hM ⟨_,hy,rfl⟩) (by norm_num)) hx
    (by linarith [product_one x y]) (by have := hM ⟨_,hy,rfl⟩; dsimp at this; linarith [y.property.2]))
  refine ⟨_,⟨z,rfl⟩,x,hh,?_⟩
  change p.M⁻¹.mulVec (p.M.mulVec ((t j).point g.hn z).val) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [p.det]; exact isUnit_one),
    Matrix.one_mulVec]

theorem near_plane {x y : H} {v : V4} {B : ℝ} (hv : lorentz v v = 1)
    (hy : y ∈ plane v) (hb : -lorentz x.val y.val ≤ B) :
    -lorentz x.val v ≤ B := by
  have hp := (CFMP7.Descent.Rigidity.projection y v x.val hv hy).1
  rw [x.property.1] at hp
  nlinarith [product_one x y]

def width (β B : ℝ) := max B ((B+1)*B/√(β^2-1))

theorem foot_bound (hn : WallNormals n) (q : Tile n) {i j : Idx} (ne : i ≠ j)
    {β B : ℝ} (hb : 1 < β) (gap : β ≤ Realization.edge q.A i j)
    {x y z : H} (hy : y ∈ plane (n (q.label i))) (hz : z ∈ plane (n (q.label j)))
    (hxy : -lorentz x.val y.val ≤ B) (hxz : -lorentz x.val z.val ≤ B)
    (hyz : -lorentz y.val z.val ≤ B) :
    -lorentz (foot hn q ne).val x.val ≤ width β B ∧
    -lorentz (foot hn q ne).val (foot hn q ne.symm).val ≤ width β B := by
  have h := (nearest_foot hn q ne).1.2.2 y hy z hz
  have hh := (CFMP7.Descent.cosh_lt (hyp_distance y z).1 (hyp_distance (foot hn q ne) (foot hn q ne.symm)).1).not.mpr (not_lt.mpr h)
  replace hh := le_of_not_gt hh
  rw [(hyp_distance _ _).2,(hyp_distance _ _).2] at hh
  have hu := hh.trans hyz
  refine ⟨?_, hu.trans (le_max_left _ _)⟩
  rw [foot_pair,lorentz_swap,q.product] at hu
  change Realization.edge q.A i j ≤ B at hu
  have h₁ := near_plane (hn.1 _) hy hxy
  have h₂ := near_plane (hn.1 _) hz hxz
  have hs : 0 < √(β^2-1) := Real.sqrt_pos.mpr (by nlinarith)
  have ht := Real.sqrt_le_sqrt (show β^2-1 ≤ Realization.edge q.A i j ^ 2 - 1 by nlinarith)
  rw [foot_formula,lorentz_scale,lorentz_add,lorentz_scale,lorentz_swap _ x.val,lorentz_swap _ x.val,
    ← mul_neg,← div_eq_inv_mul]
  apply le_trans _ (le_max_right _ _)
  have : 0 < B := by linarith
  refine div_le_div₀ (by positivity) ?_ hs ht
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ Realization.edge q.A i j by linarith)]
end CFMPA.Quant.Axis.Poles
