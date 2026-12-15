import Lean_Code.Foundations.Geometry.Orientation
import Lean_Code.Foundations.Geometry.Kernel

/-! Continuity of the orientation line away from edges. Barycentric
coordinates are homogeneous, so an affine frame on the hyperplane of
mass one is represented by a square matrix of four vertex rows. -/
noncomputable section
namespace CFMP7.Spec.Orientation
open Realization Equiv Matrix Set

/-- Block interior together with the relative interiors of its four paired
faces, excluding the truncation boundary. -/
def regular : Set Vec :=
  {x | (∑ i, x i) = 1 ∧ (∀ i, 0 ≤ x i ∧ x i < 2/3) ∧ ∀ i j, i ≠ j → 0 < x i + x j}

theorem in_standard {x : Vec} (hx : x ∈ regular) : Block Kernel.standard x :=
  (Kernel.standard_block x).mpr ⟨fun i => (hx.2.1 i).1, hx.1, fun i => (hx.2.1 i).2.le⟩

private theorem combine {x y b a z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1)
    (hx : x < z) (hy : y < z) : a*x+b*y < z := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,show b = 1 by linarith,one_mul]
    exact hy
  nlinarith only [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,
    congrArg (fun t => t*z) he]

theorem convex_regular : Convex ℝ regular := by
  intro x hx y hy a b ha hb he
  refine ⟨?_,fun i => ?_,fun i j ne => ?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      hx.1,hy.1,mul_one,he]
  · exact ⟨add_nonneg (mul_nonneg ha (hx.2.1 i).1) (mul_nonneg hb (hy.2.1 i).1),
      combine ha hb he (hx.2.1 i).2 (hy.2.1 i).2⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [combine ha hb he (neg_lt_zero.mpr (hx.2.2 i j ne))
      (neg_lt_zero.mpr (hy.2.2 i j ne))]

def midpoint (i : Idx) : Vec := fun j => if i = j then 0 else 1/3

theorem midpoint_regular (i : Idx) : midpoint i ∈ regular := by
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> simp +decide [midpoint, Fin.sum_univ_succ] <;> norm_num
  · intro j
    unfold midpoint
    split <;> norm_num
  · intro j k hjk
    unfold midpoint
    split_ifs <;> first | norm_num; done | grind

theorem move_midpoint (σ : Perm Idx) (i : Idx) : move σ (midpoint i) = midpoint (σ i) := by
  ext j
  simp [move,midpoint,Equiv.eq_symm_apply]

/-- Reflection sends the omitted vertex to twice the barycentre of the
opposite face minus that vertex. It respects the mass-one hyperplane. -/
def reflected (i : Idx) : Vec := fun j => if i = j then -1 else 2/3

def transition (i : Idx) (σ : Perm Idx) : Matrix Idx Idx ℝ :=
  ((1 : Matrix Idx Idx ℝ).updateRow i (reflected i)).submatrix id σ.symm

theorem transition_det (i : Idx) (σ : Perm Idx) :
    (transition i σ).det = -((Perm.sign σ : ℤ) : ℝ) := by
  have he : reflected i = ∑ k, reflected i k • (1 : Matrix Idx Idx ℝ) k := by
    ext j
    simp [Finset.sum_apply,Matrix.one_apply]
  rw [transition,Matrix.det_permute',Perm.sign_symm,he,Matrix.det_updateRow_sum]
  simp [reflected]

theorem transition_apply (i : Idx) (σ : Perm Idx) (x : Vec) (j : Idx) :
    (x ᵥ* transition i σ) (σ j) = if i = j then -x i else x j + (2/3)*x i := by
  simp only [transition,Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, σ.symm_apply_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : ∀ k ∈ Finset.univ.erase i,
      x k * (1 : Matrix Idx Idx ℝ).updateRow i (reflected i) k j =
        if k = j then x k else 0 := by
    intro k hk
    simp [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1,Matrix.one_apply]
  rw [Finset.sum_congr rfl he]
  by_cases h : i = j
  · subst j
    simp [reflected]
  · simp [reflected,h,Ne.symm h]
    ring

theorem transition_face (i : Idx) (σ : Perm Idx) {x : Vec} (hx : x i = 0) :
    x ᵥ* transition i σ = move σ x := by
  ext k
  obtain ⟨j,rfl⟩ := σ.surjective k
  rw [transition_apply,move_at]
  split <;> simp_all

theorem transition_mass (i : Idx) (σ : Perm Idx) (x : Vec) :
    Kernel.mass (x ᵥ* transition i σ) = Kernel.mass x := by
  unfold Kernel.mass
  rw [← Equiv.sum_comp σ]
  simp_rw [transition_apply]
  fin_cases i <;> simp +decide [Fin.sum_univ_succ] <;> ring

/-- Orientation on the regular part in the piecewise affine atlas.
A nonzero local volume density may rescale by any positive factor
when passing through an open face. -/
def RegularOrientation {T : Type} (P : Pairing T) : Prop :=
  ∃ f : T → Vec → ℝ, (∀ t, ContinuousOn (f t) regular) ∧
    (∀ t x, x ∈ regular → f t x ≠ 0) ∧
    ∀ t i x, x ∈ regular → x i = 0 →
      0 < f t x * (transition i (P.label t i)).det *
        f (P.mate t i) (x ᵥ* transition i (P.label t i))

private def side (a : ℝ) : ℤˣ := if 0 < a then 1 else -1

private theorem side_constant {f : Vec → ℝ} (hf : ContinuousOn f regular)
    (hne : ∀ x ∈ regular, f x ≠ 0) {x y : Vec} (hx : x ∈ regular) (hy : y ∈ regular) :
    side (f x) = side (f y) := by
  have he {a b : Vec} (ha : a ∈ regular) (hb : b ∈ regular)
      (h : 0 < f a) : 0 < f b := by
    by_contra! h'
    obtain ⟨z,hz,e⟩ := convex_regular.isPreconnected.intermediate_value hb ha hf
      (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨h',h.le⟩)
    exact hne _ hz e
  simp only [side, show 0 < f x ↔ 0 < f y from ⟨he hx hy,he hy hx⟩]

private theorem side_across (a b : ℝ) (s : ℤˣ) (h : 0 < a * -((s : ℤ) : ℝ) * b) :
    side b * s = -side a := by
  unfold side
  split_ifs with hb ha ha <;> rcases Int.units_eq_one_or s with e|e <;>
    norm_num [e] at h ⊢
  · exact (mul_nonneg ha.le hb.le).not_gt h
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hb.le).not_gt h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hb)).not_gt h
  · exact (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt ha) (le_of_not_gt hb)).not_gt h

theorem regular_iff_orientable {T : Type} (P : Pairing T) :
    RegularOrientation P ↔ Orientable P := by
  rw [orientable_iff_faceSigns]
  constructor
  · rintro ⟨f,hc,hn,hs⟩
    refine ⟨fun t => side (f t (midpoint 0)),fun t i => ?_⟩
    have hz : midpoint i i = 0 := by simp [midpoint]
    have h := hs t i _ (midpoint_regular i) hz
    rw [transition_det,transition_face _ _ hz,move_midpoint] at h
    dsimp only
    rw [side_constant (hc (P.mate t i)) (hn (P.mate t i)) (midpoint_regular 0) (midpoint_regular (P.label t i i)),
      side_constant (hc t) (hn t) (midpoint_regular 0) (midpoint_regular i)]
    exact side_across _ _ _ h
  · rintro ⟨ε,h⟩
    refine ⟨fun t _ => ((ε t : ℤ) : ℝ),fun _ => continuousOn_const,?_,?_⟩
    · intro t _ _
      rcases Int.units_eq_one_or (ε t) with e | e <;> norm_num [e]
    · intro t i _ _ _
      rw [transition_det]
      have he : ((ε (P.mate t i) : ℤ) : ℝ) * ((Perm.sign (P.label t i) : ℤ) : ℝ) =
          -((ε t : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun u : ℤˣ => (u : ℤ)) (h t i)
      dsimp only
      rw [mul_assoc,neg_mul,mul_comm _ (((ε (P.mate t i) : ℤ) : ℝ)),he,neg_neg]
      rcases Int.units_eq_one_or (ε t) with e | e <;> norm_num [e]

end CFMP7.Spec.Orientation
