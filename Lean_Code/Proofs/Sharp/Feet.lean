import Lean_Code.Proofs.Sharp.FourPlanes

/-! R2 §7. The actual feet of the common perpendicular on a lifted tile.
Transverse coordinates of the projected tangent are positive multiples
of the annular rays, in the same frame used by the winding calculations. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
variable {W : Type} {n : W → V4} (hn : WallNormals n) (q : Tile n) {i j k : Idx}

def foot (ne : i ≠ j) : H :=
  q.point hn ⟨corner q.A i j,(corner_mem _ ne).1⟩

theorem foot_formula (ne : i ≠ j) :
    (foot hn q ne).val = (√((edge q.A i j)^2-1))⁻¹ •
      (edge q.A i j • n (q.label i) + n (q.label j)) := by
  have hp := edge_gt_one q.A ne
  have hr : ray q.A i j = edge q.A i j • (Pi.single i (1:ℝ) : Vec) + Pi.single j 1 := by
    funext l
    simp [ray,Pi.single_apply,mul_ite]
  change q.F (Realization.normalize q.A (corner q.A i j)) = _
  rw [corner,normalize_scale _ (inv_pos.mpr (by linarith)),Realization.normalize,
    ray_square,neg_sub,hr,q.col,q.col]
  change q.F ((_ : ℝ) • (_ : Vec)) = _
  rw [map_smul,map_add,map_smul]

theorem foot_pair (ne : i ≠ j) :
    lorentz (foot hn q ne).val (foot hn q ne.symm).val =
      lorentz (n (q.label j)) (n (q.label i)) := by
  change lorentz (q.F (Realization.normalize q.A (corner q.A i j)))
    (q.F (Realization.normalize q.A (corner q.A j i))) = _
  rw [q.gram,q.product,q.A.symm j i]
  exact neg_injective (edge_length q.A ne)

theorem nearest_foot (ne : i ≠ j) :
    Foot hypDist (plane (n (q.label i))) (plane (n (q.label j)))
      (foot hn q ne) (foot hn q ne.symm) ∧
    ∀ x y, Foot hypDist (plane (n (q.label i))) (plane (n (q.label j))) x y →
      x = foot hn q ne := by
  have H (a b : Idx) (h : a ≠ b) : foot hn q h ∈ plane (n (q.label a)) :=
    (q.mem_plane hn _ _).mpr ⟨a,rfl,(corner_mem q.A h).2⟩
  exact unique_foot hyp_distance (hn.1 _) (hn.1 _) ((q.product j i).trans_lt
    (q.A.off _ _ ne.symm)) (H i j ne) (H j i ne.symm) (foot_pair hn q ne)

theorem foot_distinct (ho : Ordinary q.A) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    foot hn q hij ≠ foot hn q hik := by
  intro h
  have e := q.point_injective ho hn h
  have E := congrArg (fun x : Piece q.A => x.val j) e
  change corner q.A i j j = corner q.A i k j at E
  have hp := edge_gt_one q.A hij
  simp [corner,scale,ray,hij.symm,hjk,show edge q.A i j + 1 ≠ 0 by linarith] at E

def initial (x y : H) : V4 := y.val + lorentz y.val x.val • x.val

theorem projected_foot (hij : i ≠ j) (hik : i ≠ k) (M : Ball.Mat4)
    (ha : Ball.Aligned (M.mulVec (n (q.label i))) (M.mulVec (n (q.label j)))) :
    ∃ r : ℝ, 0 < r ∧
      rayOf (M.mulVec (initial (foot hn q hij) (foot hn q hik))) =
        (r:ℂ) * rayOf (M.mulVec (n (q.label k))) := by
  have hp := edge_gt_one q.A hik
  refine ⟨(√((edge q.A i k)^2-1))⁻¹,inv_pos.mpr (sqrt_pos.mpr (by nlinarith)),?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := ha.axial
  unfold initial
  rw [foot_formula,foot_formula]
  apply Complex.ext <;> simp [rayOf,Matrix.mulVec_add,Matrix.mulVec_smul,h1,h2,h3,h4]

end CFMPA.Sharp
