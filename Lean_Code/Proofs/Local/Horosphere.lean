import Lean_Code.Proofs.Local.IdealFrame

/-! R2 introduction, line 58. Explicit horospherical sections in null
coordinates. The Lorentz squared chord on a horosphere is the Euclidean
squared distance in its affine screen. Here the screen is a standard
two-simplex with all squared lengths scaled by 1/4. -/
noncomputable section
namespace CFMPA.Six
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set

def weights (i : Idx) : Set Vec := {w | (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ w i = 0}
def horo (i : Idx) : Set Vec := {x ∈ block | lorentz (vertex i) (frame x) = -1}
def sq (w : Vec) : ℝ := ∑ j, w j * w j
def offset (i : Idx) (w : Vec) (t : ℝ) : Vec := t • unit i + (1/4 : ℝ) • w
def screen (i : Idx) (w : Vec) := offset i w ((3+sq w)/8)

theorem offset_i (i : Idx) (w : Vec) (t : ℝ) :
    offset i w t i = t + w i / 4 := by simp [offset,unit_apply];ring

theorem offset_ne {i j : Idx} (hne : j ≠ i) (w : Vec) (t : ℝ) :
    offset i w t j = w j / 4 := by simp [offset,unit_apply,hne];ring

theorem sum_offset (i : Idx) (w : Vec) (t : ℝ) :
    (∑ j, offset i w t j) = t + (∑ j, w j) / 4 := by
  simp only [offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,sum_unit];ring

theorem offset_product (i : Idx) (w : Vec) (t : ℝ) :
    lorentz (frame (offset i w t)) (frame (offset i w t)) =
      t/2*(4*w i - 4*∑ j, w j) + (4*sq w - 4*(∑ j, w j)*(∑ j, w j))/16 := by
  change lorentz (frame (t • unit i + (1/4:ℝ) • w)) _ = _
  unfold offset
  rw [map_add,map_smul,map_smul]
  change lorentz (t • vertex i + _) (t • vertex i + _) = _
  rw [lorentz_add,lorentz_scale,lorentz_scale,
    lorentz_swap (vertex i),lorentz_add,lorentz_scale,lorentz_scale,
    (ideal i).1,lorentz_swap _ (vertex i),
    lorentz_swap (frame w) (_+_),lorentz_add,lorentz_scale,lorentz_scale,
    vertex_product,product]
  unfold sq;ring

theorem screen_mem (i : Idx) {w : Vec} (hw : w ∈ weights i) : screen i w ∈ horo i := by
  have hn : 0 ≤ sq w := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hp : 0 < (3+sq w)/8 := by positivity
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [screen,offset_i,hw.2.2]; positivity
    rw [screen,offset_ne h]; exact div_nonneg (hw.1 j) (by norm_num)
  · rw [screen,offset_product,hw.2.1,hw.2.2];ring
  · rw [time,screen,sum_offset,hw.2.1];positivity
  rw [vertex_product,screen,offset_i,sum_offset,hw.2.1,hw.2.2];ring

theorem horo_screen (i : Idx) {x : Vec} (hx : x ∈ horo i) :
    ∃ w ∈ weights i, screen i w = x := by
  let w : Vec := (4 : ℝ) • (x - x i • unit i)
  have he : x = offset i w (x i) := by
    unfold offset w; rw [smul_smul,show (1/4:ℝ)*4=1 by norm_num,one_smul,add_sub_cancel]
  have hw : w ∈ weights i := by
    refine ⟨?_,?_,by simp [w,unit_apply]⟩
    · intro j
      by_cases h : j = i
      · simp [w,unit_apply,h]
      simp [w,unit_apply,h,hx.1.1 j]
    have H := hx.2
    rw [vertex_product] at H
    simp only [w,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Finset.mul_sum,
      Finset.sum_sub_distrib,sum_unit]
    linarith
  have H := hx.1.2.1
  rw [he] at H
  rw [offset_product,hw.2.1,hw.2.2] at H
  exact ⟨w,hw,(congrArg (offset i w) (show (3 + sq w) / 8 = x i by linarith)).trans he.symm⟩

theorem chord (i : Idx) {w v : Vec} (hw : w ∈ weights i) (hv : v ∈ weights i) :
    lorentz (frame (screen i w) - frame (screen i v)) (frame (screen i w) - frame (screen i v)) =
      (∑ j, (w j - v j)^2) / 4 := by
  have e : screen i w - screen i v = offset i (w-v) ((3+sq w)/8 - (3+sq v)/8) := by
    simp only [screen,offset,sub_smul,smul_sub];abel
  rw [← map_sub,e,offset_product,Pi.sub_apply,hw.2.2,hv.2.2,
    show ∑ j, (w-v) j = 0 by simp [Finset.sum_sub_distrib,hw.2.1,hv.2.1]]
  simp only [sq,Pi.sub_apply,pow_two];ring

theorem unit_weight {i j : Idx} (hj : j ≠ i) : unit j ∈ weights i := by
  refine ⟨fun k => ?_,sum_unit _,by simp [unit_apply,hj.symm]⟩
  rw [unit_apply];split <;>norm_num

theorem equilateral {i j k : Idx} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    let d := frame (screen i (unit j)) - frame (screen i (unit k))
    lorentz d d = 1/2 := by
  dsimp only
  rw [chord i (unit_weight hj) (unit_weight hk)]
  simp [sub_sq,unit_apply,hjk.symm,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  norm_num

theorem disjoint_horo {i j : Idx} (hne : i ≠ j) : Disjoint (horo i) (horo j) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨w,hw,rfl⟩ := horo_screen i hx
  have h := hy.2
  rw [vertex_product,screen,offset_ne hne.symm,sum_offset,hw.2.1] at h
  have le : w j ≤ 1 := (Finset.single_le_sum (f := w) (fun k _ => hw.1 k)
    (Finset.mem_univ j)).trans_eq hw.2.1
  have hn : 0 ≤ sq w := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  linarith

theorem move_screen (σ : Equiv.Perm Idx) (i : Idx) (w : Vec) :
    move σ (screen i w) = screen (σ i) (move σ w) := by
  have he : sq (move σ w) = sq w := σ.symm.sum_comp (fun j => w j * w j)
  funext j
  rw [screen,screen,he,offset,offset,← move_unit]
  rfl

theorem move_horo (σ : Equiv.Perm Idx) (i : Idx) (x : Vec) :
    move σ x ∈ horo (σ i) ↔ x ∈ horo i := by
  simp only [horo,mem_setOf_eq,move_block,vertex,← move_unit,move_product]

end CFMPA.Six
