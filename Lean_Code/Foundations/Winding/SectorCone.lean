import Lean_Code.Foundations.Winding.Axial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The projected sector is exactly the image of the positive span
of the two transverse vectors. Equal open sectors give intersecting
open tetrahedral cones by adding positive axial multiples. -/
namespace CFMP7.Winding
open Ball Spec Real
noncomputable section

def clockwiseArea (u v : ℂ) : ℝ := u.im * v.re - u.re * v.im

theorem clockwiseArea_eq {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    clockwiseArea u v = ‖u‖ * ‖v‖ * Angle.sin ((u.arg : Angle) - (v.arg : Angle)) := by
  rw [← Angle.coe_sub, Angle.sin_coe, Real.sin_sub, Complex.sin_arg, Complex.sin_arg,
    Complex.cos_arg hu, Complex.cos_arg hv]
  have h1 := norm_ne_zero_iff.mpr hu
  have h2 := norm_ne_zero_iff.mpr hv
  unfold clockwiseArea
  field_simp

def unitRay (θ : Angle) : ℂ := ⟨θ.cos,θ.sin⟩

theorem unitRay_ne (θ : Angle) : unitRay θ ≠ 0 := by
  intro h
  have h1 : θ.cos = 0 := congrArg Complex.re h
  have h2 : θ.sin = 0 := congrArg Complex.im h
  have eq := Real.sin_sq_add_cos_sq θ.toReal
  rw [Angle.sin_toReal, Angle.cos_toReal,h1,h2] at eq
  norm_num at eq

theorem unitRay_arg (θ : Angle) : ((unitRay θ).arg : Angle) = θ := by
  have he : unitRay θ = (θ.cos : ℂ) + (θ.sin : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [unitRay]
  rw [he,Complex.arg_cos_add_sin_mul_I_coe_angle]

theorem area_pos {u v : ℂ} {α : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : α ∈ Set.Ioo 0 π) (he : (u.arg : Angle) - (v.arg : Angle) = (α : Angle)) :
    0 < clockwiseArea u v := by
  rw [clockwiseArea_eq hu hv,he,Angle.sin_coe]
  exact mul_pos (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
    (sin_pos_of_pos_of_lt_pi ha.1 ha.2)

theorem cone_of_sector {u v : ℂ} {θ α : ℝ} {β : Angle}
    (ho : 0 < clockwiseArea u v) (ht : θ ≤ π) (ha : α ∈ Set.Ioo 0 θ)
    (hs : -(v.arg : Angle) = -(u.arg : Angle) + (θ : Angle))
    (hb : -β = -(u.arg : Angle) + (α : Angle)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • u + b • v = unitRay β := by
  have hu : u ≠ 0 := by intro h; simp [h,clockwiseArea] at ho
  have hv : v ≠ 0 := by intro h; simp [h,clockwiseArea] at ho
  have h1 : 0 < clockwiseArea u (unitRay β) := by
    apply area_pos hu (unitRay_ne _) (show α ∈ Set.Ioo 0 π from ⟨ha.1,ha.2.trans_le ht⟩)
    rw [unitRay_arg,sub_eq_add_neg,hb]; abel
  have h2 : 0 < clockwiseArea (unitRay β) v := by
    apply area_pos (unitRay_ne _) hv (show θ-α ∈ Set.Ioo 0 π from
      ⟨sub_pos.mpr ha.2,by linarith [ha.1]⟩)
    rw [unitRay_arg,Angle.coe_sub,sub_eq_add_neg β,hs,← neg_neg β,hb]; abel
  refine ⟨_,_,div_pos h2 ho,div_pos h1 ho,?_⟩
  apply Complex.ext <;> simp <;> field_simp <;> unfold clockwiseArea <;> ring

variable {k : ℕ}

theorem before_step {θ : Fin k → ℝ} (u : Fin (k+1) → Angle)
    (hs : ∀ i : Fin k, u i.succ = u i.castSucc + (θ i : Angle))
    (i : Fin k) : u i.castSucc = u 0 + (before θ i : Angle) := by
  have aux (m : ℕ) (hm : m ≤ k) :
      u ⟨m,by omega⟩ = u 0 + ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m),
        θ j : ℝ) : Angle) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk : m < k := by omega
      have he : Finset.univ.filter (fun j : Fin k => j.val < m+1) =
          insert ⟨m,hk⟩ (Finset.univ.filter fun j : Fin k => j.val < m) := by
        ext j
        simp [Fin.ext_iff]
        omega
      change u (Fin.succ ⟨m,hk⟩) = _
      rw [hs,he,Finset.sum_insert (by simp),add_comm (θ _),Angle.coe_add,← add_assoc]
      exact congrArg (· + (θ ⟨m,hk⟩ : Angle)) (ih hk.le)
  exact aux i.val i.isLt.le

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {x y : V} {M : Mat4}

def OpenCone (p : V → V3) (t : Tet V) : Set V4 :=
  {w | ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    w = a • normal (p (t 0)) + b • normal (p (t 1)) +
      (c • normal (p (t 2)) + d • normal (p (t 3)))}

private theorem axial_span {u v w : V4} (ha : Aligned u v) (hs : 0 < u 0)
    (h1 : w 1 = 0) (h2 : w 2 = 0) : ∃ a b : ℝ, w = a • u + b • v := by
  obtain ⟨h0,hv,⟨a,b,c,d⟩,⟨ht,ht'⟩,e⟩ := ha
  simp [lorentz,a,b,c,d,← e] at h0 hv
  have he : v 3 = -u 3 := by nlinarith only [h0,hv,ht,ht']
  refine ⟨w 0/(2*u 0) + w 3/(2*u 3), w 0/(2*u 0) - w 3/(2*u 3),?_⟩
  funext j
  fin_cases j <;> simp [h1,h2,a,b,c,d,← e,he] <;> field_simp <;> ring

private theorem boost_pos (a : ℝ) : 0 < a + (|a|+1) := by linarith [neg_le_abs a]

theorem Axial.cone_meets (h : Axial p x y M) {a b c d : V} {r s t u : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (he : r • rays M p a + s • rays M p b = t • rays M p c + u • rays M p d) :
    ¬Disjoint (OpenCone p ![x,y,a,b]) (OpenCone p ![x,y,c,d]) := by
  let n (i : V) := normal (p i)
  let f := r • n a + s • n b
  let g := t • n c + u • n d
  have hw : rayOf (M.mulVec (f-g)) = 0 := by
    have hh := sub_eq_zero.mpr he
    unfold rays at hh
    rw [← hh]
    simp only [f,g,n,Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul]
    apply Complex.ext <;> simp [rayOf]
  obtain ⟨A,B,hAB⟩ := axial_span h.align h.time
    (show (M.mulVec (f-g)) 1 = 0 from congrArg Complex.re hw)
    (show (M.mulVec (f-g)) 2 = 0 from congrArg Complex.im hw)
  have heq : f-g = A • n x + B • n y := by
    have h' := congrArg ((M⁻¹).mulVec ·) hAB
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (show IsUnit M.det by rw [h.det]; exact isUnit_one),
      Matrix.one_mulVec] at h'
    exact h'
  rw [Set.not_disjoint_iff]
  refine ⟨(|A|+1) • n x + (|B|+1) • n y + f, ⟨_,_,r,s,?_,?_,hr,hs,rfl⟩,
    A+(|A|+1),B+(|B|+1),t,u,boost_pos _,boost_pos _,ht,hu,?_⟩
  · positivity
  · positivity
  change _ = _ • n x + _ • n y + g
  rw [add_smul A,add_smul B, sub_eq_iff_eq_add.mp heq]
  abel

theorem axial_sectors (hp : Representative D p) (hxy : inner D x y)
    (z : Fin (k+1) → V) (hloop : z (Fin.last k) = z 0)
    (ha : ∀ i : Fin k, 0 < A p ![x,y,z i.castSucc,z i.succ])
    (hd : Pairwise fun i j : Fin k =>
      Disjoint (OpenCone p ![x,y,z i.castSucc,z i.succ])
        (OpenCone p ![x,y,z j.castSucc,z j.succ])) :
    SectorInjective (axialAngles p x y z) ∧ ((∑ i, axialAngles p x y z i : ℝ) : Angle) = 0 := by
  obtain ⟨M,hM⟩ := axial_exists hp hxy
  let θ := axialAngles p x y z
  let U := fun i => -((rays M p (z i)).arg : Angle)
  have step (i : Fin k) : U i.succ = U i.castSucc + (θ i : Angle) :=
    hM.step hp hxy (ha i)
  have hθ (i : Fin k) : θ i ≤ π := arccos_le_pi _
  have within (i : Fin k) (α : ℝ) (hα : α ∈ Set.Ioo 0 (θ i)) :
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        a • rays M p (z i.castSucc) + b • rays M p (z i.succ) =
          unitRay (-(U 0 + ((before θ i + α : ℝ) : Angle))) := by
    refine cone_of_sector ?_ (hθ i) hα (step i) ?_
    · unfold clockwiseArea
      linarith only [hM.clockwise (ha i)]
    · rw [neg_neg,Angle.coe_add,← add_assoc,← before_step U step i]
  refine ⟨injective_of_disjoint hθ ?_,axial_loop hp hxy z hloop ha⟩
  intro i j hij α hα β hβ he
  obtain ⟨a,b,ha',hb',he1⟩ := within i α hα
  obtain ⟨c,d,hc',hd',he2⟩ := within j β hβ
  change ((before θ i + α : ℝ) : Angle) = ((before θ j + β : ℝ) : Angle) at he
  rw [he] at he1
  exact hM.cone_meets ha' hb' hc' hd' (he1.trans he2.symm) (hd hij)

end
end CFMP7.Winding

