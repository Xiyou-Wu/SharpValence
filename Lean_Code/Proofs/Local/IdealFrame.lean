import Lean_Code.Foundations.Geometry.Seam
import Lean_Code.Foundations.Descent.Linear
import Lean_Code.Foundations.Shared.Edges

/-! R2 introduction, line 58. A regular ideal tetrahedron in the
future hyperboloid, developed in the basis of its decorated null rays. -/
noncomputable section
namespace CFMPA.Six
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Real Set

def frame : Vec →ₗ[ℝ] V4 where
  toFun x := ![√3 * ∑ i, x i, x 0 + x 1 - x 2 - x 3,
    x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3]
  map_add' x y := by
    funext j
    fin_cases j <;> simp [Finset.sum_add_distrib] <;> ring
  map_smul' t x := by
    funext j
    fin_cases j <;> simp [← Finset.mul_sum] <;> ring

theorem time (x : Vec) : frame x 0 = √3 * ∑ i, x i := rfl

theorem product (x y : Vec) : lorentz (frame x) (frame y) =
    4 * (∑ i, x i * y i) - 4 * (∑ i, x i) * (∑ i, y i) := by
  change -(√3 * (∑ i, x i) * (√3 * ∑ i, y i)) + (x 0 + x 1 - x 2 - x 3) *
    (y 0 + y 1 - y 2 - y 3) + (x 0 - x 1 + x 2 - x 3) *
    (y 0 - y 1 + y 2 - y 3) + (x 0 - x 1 - x 2 + x 3) * (y 0 - y 1 - y 2 + y 3) = _
  rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  simp only [Fin.sum_univ_four]
  ring

def unit (i : Idx) : Vec := Pi.single i 1
def vertex (i : Idx) := frame (unit i)
def normal (i : Idx) := frame ((√6 / 12) • ((1 : Vec) - (3 : ℝ) • unit i))

theorem unit_apply (i j : Idx) : unit i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

theorem sum_unit (i : Idx) : ∑ j, unit i j = 1 := by simp [unit_apply]

theorem vertex_product (i : Idx) (x : Vec) :
    lorentz (vertex i) (frame x) = 4*x i - 4 * ∑ j, x j := by
  rw [vertex, product,sum_unit]
  simp [unit_apply]

theorem ideal (i : Idx) : lorentz (vertex i) (vertex i) = 0 ∧ 0 < vertex i 0 := by
  change lorentz (vertex i) (frame (unit i)) = 0 ∧ 0 < frame (unit i) 0
  rw [vertex_product,unit_apply,if_pos rfl,time,sum_unit]
  constructor <;> norm_num

theorem outward (i : Idx) (x : Vec) :
    lorentz (normal i) (frame x) = -√6 * x i := by
  rw [normal,map_smul,lorentz_scale,sub_eq_add_neg,map_add,map_neg,
    lorentz_add,show -frame ((3 : ℝ) • unit i) = (-3 : ℝ) • vertex i by simp [vertex],
    lorentz_scale,vertex_product,product]
  simp only [Pi.one_apply,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Idx,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem frame_injective : Function.Injective frame := by
  intro x y he
  funext i
  have hh := congrArg (lorentz (normal i)) he
  rw [outward,outward] at hh
  exact mul_left_cancel₀ (by norm_num : -√6 ≠ 0) hh

theorem normal_product (i j : Idx) : lorentz (normal i) (normal j) =
    if i = j then 1 else -(1 / 2) := by
  change lorentz (normal i) (frame _) = _
  rw [outward]
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,unit_apply]
  split <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

theorem angle {i j : Idx} (hne : i ≠ j) :
    Real.arccos (-lorentz (normal i) (normal j)) = 2 * π / 6 := by
  rw [normal_product, if_neg hne, neg_neg,show 2 * π / 6 = π / 3 by ring]
  exact Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm

def block : Set Vec := {x | (∀ i, 0 ≤ x i) ∧ lorentz (frame x) (frame x) = -1 ∧ 0 < frame x 0}
def face (i : Idx) : Set Vec := {x ∈ block | x i = 0}

theorem face_planes {x : Vec} (hx : x ∈ block) (i : Idx) :
    lorentz (normal i) (frame x) ≤ 0 ∧
    (x ∈ face i ↔ lorentz (normal i) (frame x) = 0) := by
  rw [outward]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hx.1 i),
    by simp [face,hx,show √6 ≠ 0 by positivity]⟩

theorem center : ∃ x ∈ block, ∀ i, 0 < x i := by
  let a := √3 / 12
  have ha : 0 < a := by unfold a; positivity
  refine ⟨fun _ => a,⟨fun _ => ha.le,?_,?_⟩,fun _ => ha⟩
  · rw [product]
    simp only [Fin.sum_univ_four,a]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [time,Fin.sum_univ_four]; positivity

theorem move_product (σ : Equiv.Perm Idx) (x y : Vec) :
    lorentz (frame (move σ x)) (frame (move σ y)) = lorentz (frame x) (frame y) := by
  rw [product,product]
  unfold move
  rw [σ.symm.sum_comp x,σ.symm.sum_comp y,σ.symm.sum_comp (fun j => x j * y j)]

theorem move_block (σ : Equiv.Perm Idx) (x : Vec) : move σ x ∈ block ↔ x ∈ block := by
  simp only [block,mem_setOf_eq,move_product,time]
  unfold move
  rw [σ.symm.sum_comp x,← σ.symm.surjective.forall (p := fun j => 0 ≤ x j)]

theorem move_unit (σ : Equiv.Perm Idx) (i : Idx) : move σ (unit i) = unit (σ i) := by
  funext j
  simp [move,unit_apply,Equiv.symm_apply_eq]

theorem move_face (σ : Equiv.Perm Idx) (i : Idx) : BijOn (move σ) (face i) (face (σ i)) := by
  refine ⟨fun x hx => ⟨(move_block σ x).mpr hx.1,(move_at _ _ _).trans hx.2⟩,?_,?_⟩
  · intro x _ y _ he
    funext j
    simpa using congrFun he (σ j)
  intro x hx
  exact ⟨move σ.symm x,⟨(move_block _ _).mpr hx.1,by simpa [move] using hx.2⟩,
    by ext; simp [move]⟩

end CFMPA.Six
