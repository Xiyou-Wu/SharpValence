import Lean_Code.Foundations.Geometry.EdgeMatch
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real Finset

theorem bearing {z : V4} (hn : ¬ (z 1 = 0 ∧ z 2 = 0)) :
    ∃ φ ∈ Set.Ico 0 (2*π), ∃ r : ℝ, 0 < r ∧ ∀ α, cross α z = r * sin (φ - α) := by
  let w : ℂ := ⟨z 1,z 2⟩
  have hw : w ≠ 0 := fun h => hn ⟨congrArg Complex.re h,congrArg Complex.im h⟩
  have hr := norm_pos_iff.mpr hw
  have H (α : ℝ) : cross α z = ‖w‖ * sin (w.arg - α) := by
    change cos α * w.im - sin α * w.re = _
    rw [sin_sub,Complex.sin_arg,Complex.cos_arg hw]
    field_simp
  rcases le_or_gt 0 w.arg with h|h
  · exact ⟨w.arg,⟨h,by linarith [Complex.arg_le_pi w,Real.pi_pos]⟩,_,hr,H⟩
  · refine ⟨w.arg + 2*π,⟨by linarith [Complex.neg_pi_lt_arg w,Real.pi_pos],by linarith⟩,
      _,hr,fun α => ?_⟩
    rw [add_sub_right_comm,sin_add_two_pi,H]

theorem of_bearing {z : V4} {φ r a b : ℝ} (hr : 0 < r)
    (H : ∀ α, cross α z = r * sin (φ - α)) (hs : b - a < π)
    (h : φ ∈ Set.Icc a b) : z ∈ wedge a b := by
  obtain ⟨hl,hu⟩ := h
  change 0 ≤ cross a z ∧ cross b z ≤ 0
  rw [H,H]
  refine ⟨mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),?_⟩
  rw [← neg_sub b φ,sin_neg,mul_neg,neg_nonpos]
  exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem bearing_of {z : V4} {φ r a b : ℝ} (hr : 0 < r)
    (H : ∀ α, cross α z = r * sin (φ - α))
    (hf : φ ∈ Set.Ico 0 (2*π)) (ha : 0 ≤ a) (hb : b ≤ 2*π) (hab : a < b)
    (h : z ∈ wedge a b) : φ ∈ Set.Icc a b ∨ φ = 0 ∧ b = 2*π := by
  obtain ⟨f0,fp⟩ := hf
  obtain ⟨h1,h2⟩ := h
  rw [H,mul_nonneg_iff_of_pos_left hr] at h1
  rw [H] at h2
  have h2 := nonpos_of_mul_nonpos_right h2 hr
  rcases lt_or_ge φ a with l|l
  · have hh : φ-a ≤ -π := le_of_not_gt fun h =>
      h1.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith) h)
    right
    have eq : φ-b+2*π ≤ 0 := by
      by_contra! h
      have hh' := sin_pos_of_pos_of_lt_pi h (by linarith)
      rw [sin_add_two_pi] at hh'
      exact h2.not_gt hh'
    constructor <;> linarith
  · left
    refine ⟨l,le_of_not_gt fun h => ?_⟩
    have hh : π ≤ φ-b := le_of_not_gt fun hu =>
      h2.not_gt (sin_pos_of_pos_of_lt_pi (by linarith) hu)
    have hh' := sin_neg_of_neg_of_neg_pi_lt (show φ-a-2*π < 0 by linarith) (by linarith)
    rw [sin_sub_two_pi] at hh'
    exact h1.not_gt hh'

variable {k : ℕ}

def start (θ : Fin k → ℝ) (i : Fin k) := ∑ j ∈ Iio i, θ j
def stop (θ : Fin k → ℝ) (i : Fin k) := start θ i + θ i

def Follows (i j : Fin k) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = k ∧ j.val = 0)

structure Turns (θ : Fin k → ℝ) : Prop where
  mem : ∀ i, θ i ∈ Set.Ioo 0 π
  sum : ∑ i, θ i = 2*π

variable {θ : Fin k → ℝ}

theorem stop_eq (θ : Fin k → ℝ) (i : Fin k) : stop θ i = ∑ j ∈ Iic i, θ j := by
  have eq : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic,mem_insert,mem_Iio]
    exact le_iff_eq_or_lt
  rw [eq,sum_insert (by simp),add_comm]
  rfl

theorem starts (θ : Fin k → ℝ) {i : Fin k} (h : i.val = 0) : start θ i = 0 := by
  have e : Iio i = ∅ := by ext j; simp; omega
  rw [start,e,sum_empty]

theorem Turns.ends (T : Turns θ) {i : Fin k} (h : i.val+1 = k) : stop θ i = 2*π := by
  have e : Iic i = univ := by ext j; simp; omega
  rw [stop_eq,e,T.sum]

theorem next_start (θ : Fin k → ℝ) {i j : Fin k} (h : i.val+1 = j.val) :
    start θ j = stop θ i := by
  have e : Iio j = Iic i := by ext m; simp; omega
  rw [stop_eq,start,e]

theorem Turns.next (T : Turns θ) {i j : Fin k} (h : Follows i j) :
    cos (start θ j) = cos (stop θ i) ∧ sin (start θ j) = sin (stop θ i) := by
  rcases h with h|⟨h,l⟩
  · rw [next_start θ h]; exact ⟨rfl,rfl⟩
  · simp [starts θ l,T.ends h]

theorem Turns.bounds (T : Turns θ) (i : Fin k) :
    0 ≤ start θ i ∧ start θ i < stop θ i ∧ stop θ i ≤ 2*π := by
  refine ⟨sum_nonneg fun j _ => (T.mem j).1.le,lt_add_of_pos_right _ (T.mem i).1,?_⟩
  rw [stop_eq,← T.sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (T.mem j).1.le

theorem Turns.order (T : Turns θ) {i j : Fin k} (h : i < j) : stop θ i ≤ start θ j := by
  rw [stop_eq]
  exact sum_le_sum_of_subset_of_nonneg
    (fun m hm => mem_Iio.mpr ((mem_Iic.mp hm).trans_lt h)) fun m _ _ => (T.mem m).1.le

theorem Turns.cover (T : Turns θ) (z : V4) : ∃ i, z ∈ wedge (start θ i) (stop θ i) := by
  have hk : 0 < k := by
    by_contra! he
    have H := T.sum
    have e : k = 0 := by omega
    subst k
    simp at H
  let last : Fin k := ⟨k-1,by omega⟩
  by_cases hn : z 1 = 0 ∧ z 2 = 0
  · exact ⟨last,by simp [wedge,cross,hn.1,hn.2]⟩
  obtain ⟨φ,hφ,r,hr,H⟩ := bearing hn
  let s := univ.filter (fun i => φ ≤ stop θ i)
  have he : s.Nonempty := ⟨last,mem_filter.mpr ⟨mem_univ _,hφ.2.le.trans_eq
    (T.ends (i := last) (by dsimp [last]; omega)).symm⟩⟩
  let i := s.min' he
  refine ⟨i,of_bearing hr H (by rw [stop,add_sub_cancel_left]; exact (T.mem i).2)
    ⟨?_,(mem_filter.mp (min'_mem s he)).2⟩⟩
  by_cases hi : i.val = 0
  · rw [starts θ hi]; exact hφ.1
  let j : Fin k := ⟨i.val-1,by omega⟩
  have hj : j.val+1 = i.val := by dsimp [j]; omega
  rw [next_start θ hj]
  by_contra! hu
  have hle : i ≤ j := min'_le s _ (mem_filter.mpr ⟨mem_univ _,hu.le⟩)
  omega

theorem Turns.leads (T : Turns θ) {i j : Fin k} (h : i < j)
    (e : stop θ i = start θ j) : Follows i j := by
  left
  by_contra ne
  let m : Fin k := ⟨i.val+1,by omega⟩
  have H := T.order (show m < j by change i.val + 1 < j.val; omega)
  have he : start θ m = stop θ i := next_start θ (by rfl)
  exact (T.bounds m).2.1.not_ge ((H.trans_eq e.symm).trans_eq he.symm)

theorem Turns.wraps (T : Turns θ) {i j : Fin k} (hi : stop θ i = 2*π)
    (hj : start θ j = 0) : Follows i j := by
  right
  constructor
  · by_contra ne
    let m : Fin k := ⟨i.val+1,by omega⟩
    have H := T.order (show i < m by change i.val < i.val + 1; omega)
    linarith [(T.bounds m).2.1,(T.bounds m).2.2]
  · by_contra ne
    let m : Fin k := ⟨0,by omega⟩
    have H := T.order (show m < j by change 0 < j.val; omega)
    linarith [(T.bounds m).1,(T.bounds m).2.1]

theorem Turns.meet (T : Turns θ) {i j : Fin k} {z : V4} (hij : i < j)
    (hi : z ∈ wedge (start θ i) (stop θ i))
    (hj : z ∈ wedge (start θ j) (stop θ j))
    (hn : ¬ (z 1 = 0 ∧ z 2 = 0)) :
    Follows i j ∧ cross (stop θ i) z = 0 ∨ Follows j i ∧ cross (stop θ j) z = 0 := by
  obtain ⟨φ,hφ,r,hr,H⟩ := bearing hn
  obtain ⟨i0,i1,i2⟩ := T.bounds i
  obtain ⟨j0,j1,j2⟩ := T.bounds j
  have hs := T.order hij
  rcases bearing_of hr H hφ i0 i2 i1 hi with ⟨a,b⟩ | ⟨a,b⟩
  · rcases bearing_of hr H hφ j0 j2 j1 hj with ⟨c,d⟩ | ⟨c,d⟩
    · left
      refine ⟨T.leads hij (by linarith),?_⟩
      rw [H,show φ = stop θ i by linarith,sub_self,sin_zero,mul_zero]
    · right
      refine ⟨T.wraps d (by linarith),?_⟩
      rw [H,c,d,zero_sub,sin_neg,sin_two_pi,neg_zero,mul_zero]
  · exfalso
    linarith

end CFMP7.Frame.Edge
