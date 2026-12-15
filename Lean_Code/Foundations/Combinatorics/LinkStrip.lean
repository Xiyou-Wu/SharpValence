import Lean_Code.Foundations.Combinatorics.HingeBody

/-! Piecewise linear straightening of a link path. The i-th sector is
    sent onto the part of the standard simplex between slopes i/N and
    (i+1)/N, allowing the two link weights to vanish simultaneously. -/
noncomputable section
namespace CFMP7.Combinatorics.Hinge

variable {k : ℕ}

def total (v : Δ) := v.val 2 + v.val 3

theorem total_nonneg (v : Δ) : 0 ≤ total v :=
  add_nonneg (v.property.1 _) (v.property.1 _)

theorem normalize (v : Δ) : v.val 0 + v.val 1 + total v = 1 := by
  have h := v.property.2
  rw [Fin.sum_univ_four] at h
  unfold total
  linarith

def weight (i : Fin (k+1)) (v : Δ) :=
  ((i.val : ℝ) * total v + v.val 3) / (k+1 : ℝ)

theorem bounds (i : Fin (k+1)) (v : Δ) : 0 ≤ weight i v ∧ weight i v ≤ total v := by
  unfold weight
  have hs := total_nonneg v
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg (by positivity) hs) (v.property.1 _))
      (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < (k+1 : ℝ))).mpr
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hv : v.val 3 ≤ total v := le_add_of_nonneg_left (v.property.1 2)
    linarith [mul_le_mul_of_nonneg_right hi hs]

def slide (v : Δ) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ total v) : Δ :=
  ⟨![v.val 0,v.val 1,total v - s,s],by
    constructor
    · intro i
      fin_cases i
      · exact v.property.1 _
      · exact v.property.1 _
      · exact sub_nonneg.mpr hs.2
      · exact hs.1
    · rw [Fin.sum_univ_four]
      change v.val 0 + v.val 1 + (total v - s) + s = 1
      linarith [normalize v]⟩

def strip (i : Fin (k+1)) (v : Δ) := slide v (weight i v) (bounds i v)

theorem slide_total (v : Δ) (s : ℝ) (hs) : total (slide v s hs) = total v :=
  sub_add_cancel _ _

theorem slide_eq {v w : Δ} (ha : v.val 0 = w.val 0) (hb : v.val 1 = w.val 1)
    (hc : v.val 3 = w.val 3) : v = w := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · have hh := normalize v
    have hh' := normalize w
    unfold total at hh hh'
    change v.val 2 = w.val 2
    linarith
  · exact hc

theorem locate (k : ℕ) {s q : ℝ} (h : 0 ≤ q) (hl : q ≤ (k+1 : ℝ) * s) :
    ∃ i : Fin (k+1), 0 ≤ q - i.val * s ∧ q - i.val * s ≤ s := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    simp at hl ⊢
    exact ⟨h,hl⟩
  | succ k ih =>
    by_cases hn : q ≤ (k+1 : ℝ) * s
    · obtain ⟨i,hi⟩ := ih hn
      exact ⟨i.castSucc,hi⟩
    · refine ⟨Fin.last (k+1),?_⟩
      simp only [Fin.val_last,Nat.cast_succ] at hl ⊢
      constructor <;> linarith

theorem strip_onto (k : ℕ) (v : Δ) : ∃ (i : Fin (k+1)) (w : Δ), strip i w = v := by
  have hp : 0 < (k+1 : ℝ) := by positivity
  obtain ⟨i,hi⟩ := locate k (mul_nonneg hp.le (v.property.1 3))
    (mul_le_mul_of_nonneg_left (show v.val 3 ≤ total v from
      le_add_of_nonneg_left (v.property.1 2)) hp.le)
  let w := slide v _ hi
  refine ⟨i,w,slide_eq rfl rfl ?_⟩
  change weight i w = v.val 3
  rw [weight,show total w = total v from slide_total _ _ _]
  apply (div_eq_iff hp.ne').mpr
  change i.val * total v + ((k+1 : ℝ) * v.val 3 - i.val * total v) = _
  ring

theorem strip_cont (i : Fin (k+1)) : Continuous (strip i) := by
  have hs : Continuous total := (cont_coord 2).add (cont_coord 3)
  have hw : Continuous (weight i) := ((continuous_const.mul hs).add (cont_coord 3)).div_const _
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  fin_cases j
  · exact cont_coord 0
  · exact cont_coord 1
  · exact hs.sub hw
  · exact hw


theorem strip_iff {i j : Fin (k+1)} {v w : Δ} :
    strip i v = strip j w ↔
      v.val 0 = w.val 0 ∧ v.val 1 = w.val 1 ∧
        i.val * total v + v.val 3 = j.val * total w + w.val 3 := by
  have hw : weight i v = weight j w ↔
      i.val * total v + v.val 3 = j.val * total w + w.val 3 :=
    div_left_inj' (show (k+1 : ℝ) ≠ 0 by positivity)
  constructor
  · intro h
    exact ⟨congrFun (congrArg Subtype.val h) 0,congrFun (congrArg Subtype.val h) 1,
      hw.mp (congrFun (congrArg Subtype.val h) 3)⟩
  · rintro ⟨a,b,c⟩
    exact slide_eq a b (hw.mpr c)

theorem strip_inj (i : Fin (k+1)) : Function.Injective (strip i) := by
  intro v w h
  obtain ⟨a,b,c⟩ := strip_iff.mp h
  have hs : total v = total w := by linarith [normalize v,normalize w]
  rw [hs] at c
  exact slide_eq a b (add_left_cancel c)

theorem strip_lt {i j : Fin (k+1)} {v w : Δ} (h : i < j)
    (he : strip i v = strip j w) :
    v.val 2 = 0 ∧ w.val 3 = 0 ∧ (i.val + 1 = j.val ∨ total v = 0) := by
  obtain ⟨a,b,c⟩ := strip_iff.mp he
  have hs : total w = total v := by linarith [normalize v,normalize w]
  rw [hs] at c
  have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_right hle (total_nonneg v)
  have he' : total v = v.val 2 + v.val 3 := rfl
  refine ⟨by linarith [v.property.1 2,w.property.1 3],
    by linarith [v.property.1 2,w.property.1 3],?_⟩
  by_cases hp : total v = 0
  · exact Or.inr hp
  · left
    have e : (i.val : ℝ) + 1 = j.val := by
      exact mul_right_cancel₀ hp (by linarith [v.property.1 2,w.property.1 3])
    exact_mod_cast e

end CFMP7.Combinatorics.Hinge

