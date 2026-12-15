import Lean_Code.Proofs.Descent.OctFace

/-! R2 line 116. The tetrahedral labels act by actual Klein isometries.
Their restrictions pair exactly the lateral ideal triangles. -/
noncomputable section
namespace CFMPA.Oct.Opening
open CFMPA.Density CFMP7 CFMP7.Realization CFMP7.Spec Set Real
open CFMP7.Descent.Rigidity
open scoped Classical

variable (σ : Equiv.Perm Idx)

def relabel (y : Param) := body (move σ (wt y))

theorem wt_relabel (y : Param) (i : Idx) : wt (relabel σ y) (σ i) = wt y i := by
  rw [relabel,wt_body,move_at]
  rw [← Equiv.sum_comp σ]
  simp only [move_at,total]

theorem undo (y : Param) : relabel σ.symm (relabel σ y) = y := by
  apply wt_injective
  funext i
  exact (by simpa only [Equiv.symm_apply_apply,wt_relabel] using
    wt_relabel σ.symm (relabel σ y) (σ i))

theorem relabel_cont : Continuous (relabel σ) := by
  have hc : Continuous CFMPA.Oct.inv := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [CFMPA.Oct.inv] <;> fun_prop
  have he : Continuous (fun y : Param => fun k : Fin 3 => move σ (wt y) k.succ) :=
    continuous_pi fun k => (continuous_apply _).comp (point_cont.comp hc)
  exact continuous_const.add (lin.continuous.comp he)

def symmetry : Param ≃ₜ Param where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := undo σ
  right_inv := undo σ.symm
  continuous_toFun := relabel_cont _
  continuous_invFun := relabel_cont _

theorem poly_iff (y : Param) : relabel σ y ∈ oct ↔ y ∈ oct := by
  rw [wt_mem,wt_mem,← σ.forall_congr_right]
  simp only [wt_relabel]

theorem side_iff (y : Param) (i : Idx) (cut : Bool) :
    relabel σ y ∈ face (σ i) cut ↔ y ∈ face i cut := by
  simp only [face,mem_setOf_eq,poly_iff,wt_relabel]

theorem prod_eq (y z : Param) : prod (relabel σ y) (relabel σ z) = prod y z := by
  rw [prod_wt,prod_wt,← Equiv.sum_comp σ]
  simp only [wt_relabel]

theorem carries_tip {i j : Idx} (ne : i ≠ j) :
    relabel σ (tip (Glue.index i j)) = tip (Glue.index (σ i) (σ j)) := by
  apply wt_injective
  funext l
  obtain ⟨k,rfl⟩ := σ.surjective l
  simp only [wt_relabel,tip_pair i j ne,tip_pair _ _ (σ.injective.ne ne),σ.injective.eq_iff]

def ray (y : Param) : V4 := ![1,y 0,y 1,y 2]

theorem ray_pair (y z : Param) : lorentz (ray y) (ray z) = prod y z - 1 := by
  rw [prod,Fin.sum_univ_three]
  change -(1*1) + y 0*z 0 + y 1*z 1 + y 2*z 2 = _
  ring

theorem norm_lt {y : Param} (hy : y ∈ oct) (hn : ∀ u, tip u ≠ y) : prod y y < 1 := by
  apply lt_of_le_of_ne _ (fun h => by obtain ⟨u,hu⟩ := (ideal_corners hy).mp h; exact hn u hu)
  have he : (∑ i, wt y i * wt y i) ≤ ∑ i, wt y i * (1/2) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (((wt_mem y).mp hy i).2) (((wt_mem y).mp hy i).1)
  rw [← Finset.sum_mul,total] at he
  rw [prod_wt]
  linarith

def hyper (y : Param) (hy : prod y y < 1) : H :=
  let a := (√(1 - prod y y))⁻¹
  have h : lorentz (a • ray y) (a • ray y) = -1 := by
    rw [lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,ray_pair,← mul_assoc,← pow_two]
    unfold a
    rw [inv_pow,sq_sqrt (sub_nonneg.mpr hy.le)]
    field_simp [(sub_pos.mpr hy).ne']
    linarith
  ⟨_,h,mul_pos (inv_pos.mpr (sqrt_pos.mpr (sub_pos.mpr hy))) (show 0 < ray y 0 from one_pos)⟩

theorem hyp_pair (y z : Param) (hy : prod y y < 1) (hz : prod z z < 1) :
    hypDist (hyper y hy) (hyper z hz) =
      Hyperbolic.invCosh (-((√(1-prod y y))⁻¹ * ((√(1-prod z z))⁻¹ * (prod y z - 1)))) := by
  simp only [hypDist,hyper,lorentz_scale]
  rw [lorentz_swap _ (_ • _),lorentz_scale,lorentz_swap,ray_pair]

theorem isometry (y z : Param) (hy : prod y y < 1) (hz : prod z z < 1) :
    hypDist (hyper (relabel σ y) ((prod_eq σ y y).trans_lt hy))
      (hyper (relabel σ z) ((prod_eq σ z z).trans_lt hz)) =
    hypDist (hyper y hy) (hyper z hz) := by
  simp only [hyp_pair,prod_eq]

end CFMPA.Oct.Opening
