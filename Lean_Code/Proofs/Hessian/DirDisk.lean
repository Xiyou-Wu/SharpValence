import Lean_Code.Proofs.Sharp.Model

/-! Compact cosh disks in the upper half-plane and a coarse estimate
for the cosh distance between two points of a common disk. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Topology

theorem D_symm (x y : H) : D x y = D y x := by unfold D; ring

theorem D_cont (x : H) : Continuous (fun y => D y x) := by
  unfold D
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro y
  have hx := x.property
  have hy := y.property
  positivity

theorem D_ineq {x y : H} {r : ℝ} : D x y ≤ r ↔
    (x.val.1-y.val.1)^2 + (x.val.2-r*y.val.2)^2 + y.val.2^2 ≤ (r*y.val.2)^2 := by
  have hx := x.property
  have hy := y.property
  rw [D,div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem D_compact (x : H) (r : ℝ) : IsCompact {z | D z x ≤ r} := by
  have hx := x.property
  let f := fun z : XY => (z.1-x.val.1)^2 + (z.2-r*x.val.2)^2 + x.val.2^2
  let T := {z : XY | 0 ≤ z.2} ∩ {z | f z ≤ (r*x.val.2)^2}
  have he : Subtype.val '' {z | D z x ≤ r} = T := by
    ext z
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property.le,D_ineq.mp hz⟩
    rintro ⟨hz,h⟩
    have hp : 0 < z.2 := by
      change 0 ≤ z.2 at hz
      rcases hz.eq_or_lt with he|he
      · change f z ≤ _ at h
        unfold f at h
        rw [← he] at h
        nlinarith [sq_nonneg (z.1-x.val.1)]
      exact he
    exact ⟨⟨z,hp⟩,D_ineq.mpr h,rfl⟩
  rw [IsEmbedding.subtypeVal.isCompact_iff,he]
  have hc : IsClosed T := (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (show Continuous f by unfold f; fun_prop) continuous_const)
  let a := |r*x.val.2|
  refine (isCompact_Icc (a := (x.val.1-a,r*x.val.2-a)) (b := (x.val.1+a,r*x.val.2+a))).of_isClosed_subset hc ?_
  rintro z ⟨_,hz⟩
  change f z ≤ _ at hz
  unfold f at hz
  have ha : |z.1-x.val.1| ≤ a := sq_le_sq.mp (by nlinarith [sq_nonneg (z.2-r*x.val.2)])
  have hb : |z.2-r*x.val.2| ≤ a := sq_le_sq.mp (by nlinarith [sq_nonneg (z.1-x.val.1)])
  rw [abs_le] at ha hb
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩

private theorem D_bound_y {x z : H} {r : ℝ} (h : D z x ≤ r) :
    z.val.2 ≤ 2*r*x.val.2 := by
  have hz := z.property
  have hx := x.property
  rw [D,div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ hz
  nlinarith [sq_nonneg (z.val.1-x.val.1)]

theorem D_pair {o z x : H} {r : ℝ} (hr : 0 < r)
    (ho : D z o ≤ r) (hx : D z x ≤ r) : D o x ≤ 8*r^2 := by
  have hp := z.property
  have hq := x.property
  have hu := o.property
  have h₁ := mul_le_mul_of_nonneg_right (D_bound_y ho) (show 0 ≤ r*x.val.2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (D_bound_y hx) (show 0 ≤ r*o.val.2 by positivity)
  rw [D,div_le_iff₀ (by positivity)] at ho hx ⊢
  linarith [sq_nonneg (o.val.1+x.val.1-2*z.val.1),sq_nonneg z.val.2,
    sq_nonneg x.val.2,sq_nonneg o.val.2]

end CFMPA.Dir
