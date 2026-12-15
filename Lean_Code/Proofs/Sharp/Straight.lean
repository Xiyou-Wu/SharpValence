import Lean_Code.Proofs.Sharp.Feet
import Mathlib.Analysis.Convex.StdSimplex

/-! R2 L1769–1774. The geodesic straightening of an actual truncation
triangle from the three feet, with all side coordinates retained. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped Classical
variable (A : Realization.Gram) {i : Idx}

abbrev Other (i : Idx) := { j : Idx // i ≠ j }
abbrev Bary (i : Idx) := ↥(stdSimplex ℝ (Other i))
abbrev SectionAt (A : Realization.Gram) (i : Idx) :=
  { x : Vec // Block A x ∧ row A x i = 0 }

def normalizedRay (j : Other i) := Realization.normalize A (corner A i j.val)
def blend (t : Bary i) : Vec := ∑ j : Other i, t.val j • normalizedRay A j

private theorem scale_ray (j : Other i) :
    normalizedRay A j = scale (√((edge A i j.val)^2-1))⁻¹ (ray A i j.val) := by
  unfold normalizedRay corner
  rw [normalize_scale _ (inv_pos.mpr (by linarith [edge_gt_one A j.property])),
    Realization.normalize,ray_square,neg_sub]

theorem blend_other (t : Bary i) (j : Other i) :
    blend A t j.val = t.val j * (√((edge A i j.val)^2-1))⁻¹ := by
  unfold blend
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [scale_ray,scale,ray,j.property.symm]
  · intro l _ hl
    have ne : j.val ≠ l.val := fun h => hl (Subtype.ext h.symm)
    simp [scale_ray,scale,ray,ne,j.property.symm]
  · simp

private theorem blend_nonneg (t : Bary i) (k) : 0 ≤ blend A t k := by
  unfold blend
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (t.property.1 _) (mul_nonneg (by positivity)
    ((corner_mem A j.property).1.nonneg _))

private theorem blend_row (t : Bary i) (k) :
    row A (blend A t) k = ∑ j : Other i, t.val j *
      ((√(-form A (corner A i j.val) (corner A i j.val)))⁻¹ * row A (corner A i j.val) k) := by
  simp only [row,blend,Finset.sum_apply,Finset.sum_mul,Pi.smul_apply,smul_eq_mul,
    normalizedRay,Realization.normalize,scale]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

private theorem root_pos (j : Other i) : 0 < √((edge A i j.val)^2-1) :=
  sqrt_pos.mpr (by nlinarith [edge_gt_one A j.property])

theorem blend_pos (t : Bary i) : 0 < ∑ k, blend A t k := by
  have H := t.property.2
  obtain ⟨j,hj⟩ : ∃ j, 0 < t.val j := by
    by_contra! h
    have H' := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
    linarith
  exact Finset.sum_pos' (fun k _ => blend_nonneg A t k) ⟨j.val,Finset.mem_univ _,
    (blend_other A t j).symm ▸ mul_pos hj (inv_pos.mpr (root_pos A j))⟩

def cutMap (t : Bary i) : SectionAt A i := by
  let c := (∑ k, blend A t k)⁻¹
  have hc : 0 < c := inv_pos.mpr (blend_pos A t)
  refine ⟨scale c (blend A t),⟨fun k => mul_nonneg hc.le (blend_nonneg A t k),?_,?_⟩,?_⟩
  · simp only [scale,← Finset.mul_sum,c,inv_mul_cancel₀ (blend_pos A t).ne']
  · intro k
    rw [row_scale,blend_row]
    refine mul_nonpos_of_nonneg_of_nonpos hc.le (Finset.sum_nonpos fun j _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (t.property.1 _)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ((corner_mem A j.property).1.cut _))
  · rw [row_scale,blend_row]
    simp [(fun j : Other i => (corner_mem A j.property).2)]

private def weight (x : SectionAt A i) (j : Other i) := x.val j.val * √((edge A i j.val)^2-1)

private theorem total_weight (x : SectionAt A i) : 0 < ∑ j, weight A x j := by
  obtain ⟨j,hj,h⟩ := x.property.1.another i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (x.property.1.nonneg _) (root_pos A k).le)
    ⟨⟨j,hj⟩,Finset.mem_univ _,mul_pos h (root_pos A ⟨j,hj⟩)⟩

def baryOf (x : SectionAt A i) : Bary i :=
  ⟨fun j => (∑ l, weight A x l)⁻¹ * weight A x j,
    fun j => mul_nonneg (inv_pos.mpr (total_weight A x)).le
      (mul_nonneg (x.property.1.nonneg _) (root_pos A j).le),
    by rw [← Finset.mul_sum,inv_mul_cancel₀ (total_weight A x).ne']⟩

theorem bary_cutMap (t : Bary i) : baryOf A (cutMap A t) = t := by
  let c := (∑ k, blend A t k)⁻¹
  have hc : 0 < c := inv_pos.mpr (blend_pos A t)
  have he (j) : weight A (cutMap A t) j = c * t.val j := by
    change c * blend A t j.val * √((edge A i j.val)^2-1) = _
    rw [blend_other]
    field_simp [(root_pos A j).ne']
  apply Subtype.ext
  funext j
  simp only [baryOf,he,← Finset.mul_sum,t.property.2,mul_one]
  field_simp

theorem cutMap_bary (x : SectionAt A i) : cutMap A (baryOf A x) = x := by
  let c := (∑ j, weight A x j)⁻¹
  have hc : 0 < c := inv_pos.mpr (total_weight A x)
  let t := baryOf A x
  have he (j) (h : i ≠ j) : blend A t j = c * x.val j := by
    have H := blend_other A t ⟨j,h⟩
    rw [H]
    change c * (x.val j * √((edge A i j)^2-1)) * (√((edge A i j)^2-1))⁻¹ = _
    have hr : 0 < √((edge A i j)^2-1) := root_pos A ⟨j,h⟩
    field_simp
  have hi : blend A t i = c * x.val i := by
    have H : row A (blend A t) i = 0 := by
      rw [blend_row]
      simp [(fun j : Other i => (corner_mem A j.property).2)]
    have H' : row A (scale c x.val) i = 0 := by rw [row_scale,x.property.2,mul_zero]
    unfold row at H H'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),A.diag,mul_one] at H H'
    have h : ∑ j ∈ Finset.univ.erase i, blend A t j * A.g i j =
        ∑ j ∈ Finset.univ.erase i, scale c x.val j * A.g i j :=
      Finset.sum_congr rfl fun j hj => congrArg (· * A.g i j)
        (he j (Finset.mem_erase.mp hj).1.symm)
    rw [h] at H
    exact add_right_cancel (H.trans H'.symm)
  have he' : blend A t = scale c x.val := funext fun j => by
    by_cases h : i = j
    · subst j; exact hi
    exact he _ h
  apply Subtype.ext
  change scale (∑ k, blend A t k)⁻¹ (blend A t) = x.val
  rw [he']
  funext k
  simp only [scale,← Finset.mul_sum,x.property.1.total,mul_one]
  field_simp

theorem cutMap_cont : Continuous (cutMap A (i := i)) := by
  have h : Continuous (fun t : Bary i => blend A t) := by
    unfold blend
    exact continuous_finset_sum _ (fun j _ => ((continuous_apply j).comp
      continuous_subtype_val).smul continuous_const)
  have hs : Continuous (fun t : Bary i => ∑ k, blend A t k) := by
    exact continuous_finset_sum _ fun k _ => (continuous_apply k).comp h
  exact ((hs.inv₀ (fun t => (blend_pos A t).ne')).smul h).subtype_mk _

def straightSection (i : Idx) : Bary i ≃ₜ SectionAt A i :=
  let e : Bary i ≃ SectionAt A i := ⟨cutMap A,baryOf A,bary_cutMap A,cutMap_bary A⟩
  letI : CompactSpace (Bary i) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex _)
  e.toHomeomorphOfContinuousClosed (cutMap_cont A) (cutMap_cont A).isClosedMap

theorem straight_side (t : Bary i) (j : Other i) :
    (straightSection A i t).val j.val = 0 ↔ t.val j = 0 := by
  change (∑ k, blend A t k)⁻¹ * blend A t j.val = 0 ↔ _
  rw [blend_other]
  simp [(blend_pos A t).ne',(root_pos A j).ne']

def permOther (σ : Equiv.Perm Idx) (i : Idx) : Other i ≃ Other (σ i) where
  toFun j := ⟨σ j.val,σ.injective.ne j.property⟩
  invFun j := ⟨σ.symm j.val,fun h => j.property ((congrArg σ h).trans (σ.apply_symm_apply _))⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)

theorem straight_glues {B : Realization.Gram} {l : Idx} {σ : Equiv.Perm Idx}
    (h : Matches A B l σ) (ne : i ≠ l) (t : Bary i) (s : Bary (σ i))
    (hl : t.val ⟨l,ne⟩ = 0)
    (hs : ∀ j, s.val (permOther σ i j) = t.val j) :
    move σ (straightSection A i t).val = (straightSection B (σ i) s).val := by
  let x := straightSection A i t
  have hx : x.val l = 0 := (straight_side A t ⟨l,ne⟩).mpr hl
  let y : SectionAt B (σ i) :=
    ⟨move σ x.val,(h.maps_face x.property.1 hx).1,(h.row_move hx ne).trans x.property.2⟩
  have e (j) : weight B y (permOther σ i j) = weight A x j := by
    change move σ x.val (σ j.val) * √((edge B (σ i) (σ j.val))^2-1) = _
    rw [move_at]
    by_cases hj : j.val = l
    · simp [weight,hj,hx]
    simp [weight,edge,h i j.val ne hj]
  have hb : baryOf B y = s := by
    apply Subtype.ext
    funext j
    obtain ⟨k,rfl⟩ := (permOther σ i).surjective j
    rw [hs,← show baryOf A x = t from bary_cutMap A t]
    unfold baryOf
    simp only [← Equiv.sum_comp (permOther σ i) (weight B y),e]
  exact congrArg (fun z : SectionAt B (σ i) => z.val)
    ((cutMap_bary B y).symm.trans (congrArg (cutMap B) hb))

variable {W : Type} {n : W → V4} (hn : WallNormals n) (q : Tile n)

def sectionPoint (x : SectionAt q.A i) := q.point hn ⟨x.val,x.property.1⟩

theorem straight_formula (t : Bary i) :
    (sectionPoint hn q (straightSection q.A i t)).val =
      CFMP7.Descent.Rigidity.normalize
        (∑ j : Other i, t.val j • (foot hn q j.property).val) := by
  have he : ∑ j : Other i, t.val j • (foot hn q j.property).val = q.F (blend q.A t) := by
    rw [blend,map_sum]
    simp only [map_smul]
    rfl
  change q.F (Realization.normalize q.A (scale (∑ k, blend q.A t k)⁻¹ (blend q.A t))) = _
  rw [normalize_scale _ (inv_pos.mpr (blend_pos q.A t)),he,CFMP7.Descent.Rigidity.normalize,
    q.gram]
  change q.F ((_ : ℝ) • blend q.A t) = _
  rw [map_smul]

theorem straight_homeo (ho : Ordinary q.A) (i : Idx) :
    ∃ e : Bary i ≃ₜ Set.range (sectionPoint (i := i) hn q),
      ∀ t, ((e t).val).val =
        CFMP7.Descent.Rigidity.normalize
          (∑ j : Other i, t.val j • (foot hn q j.property).val) := by
  have hi : Function.Injective (sectionPoint (i := i) hn q) :=
    fun x y h => Subtype.ext (congrArg (fun z : Piece q.A => z.val) (q.point_injective ho hn h))
  have hc : Continuous (sectionPoint (i := i) hn q) := by
    have H : Continuous (q.point hn) :=
      (q.F.continuous_of_finiteDimensional.comp
        (Hyperbolic.continuous_normalize q.A)).subtype_mk _
    exact H.comp (continuous_subtype_val.subtype_mk _)
  letI : CompactSpace (Bary i) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex _)
  let e := (straightSection q.A i).toEquiv.trans (Equiv.ofInjective _ hi)
  have he : Continuous e := (hc.comp (straightSection q.A i).continuous).subtype_mk _
  exact ⟨e.toHomeomorphOfContinuousClosed he he.isClosedMap,straight_formula hn q⟩

def footDirection (a : Equiv.Perm Idx) (M : Ball.Mat4) (k : Idx) (hk : (0 : Idx) ≠ k) :=
  rayOf (M.mulVec (initial (foot hn q (a.injective.ne (by decide : (0:Idx) ≠ 1)))
    (foot hn q (a.injective.ne hk))))

def footAngle (a : Equiv.Perm Idx) (M : Ball.Mat4) : ℝ :=
  (((footDirection hn q a M 3 (by decide)).arg : Angle) -
    ((footDirection hn q a M 2 (by decide)).arg : Angle)).toReal

theorem angle_of_branch {a : Equiv.Perm Idx} {ω : ℝ}
    (h : cornerTurn q a ω) (hω : |ω| < π) :
    ∃ M : Ball.Mat4, M.det = 1 ∧
      (∀ u v, lorentz (M.mulVec u) (M.mulVec v) = lorentz u v) ∧
      Ball.Aligned (M.mulVec (n (q.label (a 0)))) (M.mulVec (n (q.label (a 1)))) ∧
      0 < M.mulVec (n (q.label (a 0))) 0 ∧ footAngle hn q a M = ω := by
  obtain ⟨M,hd,hi,ha,ht,he⟩ := h
  refine ⟨M,hd,hi,ha,ht,?_⟩
  have H (k : Idx) (hk : (0 : Idx) ≠ k) :
      (footDirection hn q a M k hk).arg = (rayOf (M.mulVec (n (q.label (a k))))).arg := by
    obtain ⟨r,hr,hray⟩ := projected_foot hn q (a.injective.ne (by decide : (0:Idx) ≠ 1))
      (a.injective.ne hk) M ha
    rw [footDirection,hray,Complex.arg_real_mul _ hr]
  rw [footAngle,H,H,← he]
  exact Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hω).1,(abs_lt.mp hω).2.le⟩

end CFMPA.Sharp
