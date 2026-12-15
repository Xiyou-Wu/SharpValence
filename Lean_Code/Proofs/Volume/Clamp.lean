import Lean_Code.Proofs.Volume.Pairs
import Mathlib.Analysis.Calculus.MeanValue

/-! R2 §10, substitute for the double integral qua:int. We use both clipped
paths but compare one-sided derivatives to a quadratic model, including ties. -/
noncomputable section
namespace CFMPA.Volume
open Set Filter
abbrev I := Fin 6
def Box (a b : ℝ) : Set Six := {x | ∀ i, x i ∈ Icc a b}
def diag (t : ℝ) : Six := fun _ => t

/-- Chain rule along right differentiable paths in the six variables. -/
def DAlong (a b : ℝ) (F : Six → ℝ) (G : I → Six → ℝ) : Prop :=
  ContinuousOn F (Box a b) ∧ ∀ (x : ℝ → Six) (t : ℝ) (v : Six), x t ∈ Box a b →
    (∀ i, HasDerivWithinAt (fun s => x s i) (v i) (Ici t) t) →
    HasDerivWithinAt (fun s => F (x s)) (∑ i, G i (x t)*v i) (Ici t) t

def Extreme (x : Six) (i j : I) := i ≠ j ∧ (∀ k, x k ≤ x i) ∧ (∀ k, x j ≤ x k)

private theorem dmin (c t : ℝ) :
    HasDerivWithinAt (fun s => min c s) (if t < c then 1 else 0) (Ici t) t := by
  split_ifs with h
  · apply (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq _ (min_eq_right h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
    exact min_eq_right (le_of_lt hs)
  · apply (hasDerivWithinAt_const t (Ici t) c).congr_of_eventuallyEq _ (min_eq_left (le_of_not_gt h))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact min_eq_left ((le_of_not_gt h).trans hs)

private theorem dmax (c t : ℝ) :
    HasDerivWithinAt (fun s => max c s) (if c ≤ t then 1 else 0) (Ici t) t := by
  split_ifs with h
  · apply (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq _ (max_eq_right h)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact max_eq_right (h.trans hs)
  · apply (hasDerivWithinAt_const t (Ici t) c).congr_of_eventuallyEq _ (max_eq_left (le_of_not_ge h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with s hs
    exact max_eq_left (le_of_lt hs)

private theorem push_max {a b : ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ}
    (dg : ∀ i, DAlong a b (G i) (H i))
    (hH : ∀ x ∈ Box a b, ∀ i j, Extreme x i j → 0 ≤ H i j x)
    {x : Six} (hx : x ∈ Box a b) {i : I} (hm : ∀ k, x k ≤ x i) :
    G i x ≤ G i (diag (x i)) := by
  let w : ℝ → Six := fun t j => max (x j) t
  have hw : MapsTo w (Icc a (x i)) (Box a b) := fun t ht j =>
    ⟨le_max_of_le_left (hx j).1, max_le (hx j).2 (ht.2.trans (hx i).2)⟩
  let v : ℝ → Six := fun t j => if x j ≤ t then 1 else 0
  have hw₀ : w a = x := funext (fun j => max_eq_left (hx j).1)
  have hw₁ : w (x i) = diag (x i) := funext (fun j => max_eq_right (hm j))
  have he : G i (w a) ≤ G i (w (x i)) := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun _ => G i (w a)) (f' := fun _ => 0)
      continuousOn_const (fun t _ => hasDerivWithinAt_const t _ _) (B := fun t => G i (w t))
      (B' := fun t => ∑ j, H i j (w t)*v t j) le_rfl
      ((dg i).1.comp (show ContinuousOn w _ by unfold w; fun_prop) hw)
      (fun t ht => (dg i).2 w t (v t) (hw (Ico_subset_Icc_self ht)) (fun j => dmax (x j) t))
      ?_ (show x i ∈ Icc a (x i) from ⟨(hx i).1,le_rfl⟩)
    intro t ht
    apply Finset.sum_nonneg
    intro j _
    by_cases hj : x j ≤ t
    · simp only [v, if_pos hj, mul_one]
      apply hH _ (hw (Ico_subset_Icc_self ht))
      refine ⟨fun h => ht.2.not_ge (h ▸ hj), fun k => ?_, fun k => ?_⟩
      · exact max_le_max (hm k) le_rfl
      · exact max_le_max (hj.trans (le_max_right _ _)) (le_max_right _ _) |>.trans
          (max_self _).le
    · simp [v,hj]
  rwa [hw₀,hw₁] at he

theorem clip_compare {a b : ℝ} {F : Six → ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ}
    (df : DAlong a b F G) (dg : ∀ i, DAlong a b (G i) (H i))
    (hH : ∀ x ∈ Box a b, ∀ i j, Extreme x i j → 0 ≤ H i j x)
    (hs : ∀ t ∈ Icc a b, ∀ i j, G i (diag t) = G j (diag t))
    {x : Six} (hx : x ∈ Box a b) :
    F x ≤ (∑ i, F (diag (x i))) / 6 := by
  let w : ℝ → Six := fun t j => min (x j) t
  have hw : MapsTo w (Icc a b) (Box a b) := fun t ht j =>
    ⟨le_min (hx j).1 ht.1, min_le_of_left_le (hx j).2⟩
  let v : ℝ → Six := fun t j => if t < x j then 1 else 0
  have hw₀ : w a = diag a := funext (fun j => min_eq_right (hx j).1)
  have hw₁ : w b = x := funext (fun j => min_eq_left (hx j).2)
  have hdiag (t : ℝ) (ht : t ∈ Icc a b) : diag t ∈ Box a b := fun _ => ht
  have hc (i : I) : ContinuousOn (fun t => F (diag (w t i))) (Icc a b) :=
    df.1.comp (f := fun t => diag (w t i)) (by unfold diag w; fun_prop)
      (fun t ht => hdiag _ (hw ht i))
  have hder (t : ℝ) (ht : t ∈ Ico a b) (i : I) :
      HasDerivWithinAt (fun s => F (diag (w s i))) (6*G i (diag (w t i))*v t i) (Ici t) t := by
    have hh := hw (Ico_subset_Icc_self ht) i
    convert df.2 (fun s => diag (w s i)) t (diag (v t i)) (hdiag _ hh)
      (fun _ => dmin (x i) t) using 1
    symm
    calc
      _ = ∑ _j : I, G i (diag (w t i))*v t i := Finset.sum_congr rfl (fun j _ => congrArg (· * v t i) (hs _ hh j i))
      _ = _ := by simp [I,mul_assoc]
  have he : F (w b) ≤ (∑ i, F (diag (w b i))) / 6 := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun t => F (w t)) (f' := fun t => ∑ i, G i (w t)*v t i)
      (df.1.comp (show ContinuousOn w _ by unfold w; fun_prop) hw)
      (fun t ht => df.2 w t (v t) (hw (Ico_subset_Icc_self ht)) (fun i => dmin (x i) t))
      (B := fun t => (∑ i, F (diag (w t i)))/6)
      (B' := fun t => (∑ i, 6*G i (diag (w t i))*v t i)/6)
      (by simp only [hw₀]; simp [diag])
      (by exact (continuousOn_finset_sum _ (fun i _ => hc i)).div_const _)
      (fun t ht => (HasDerivWithinAt.fun_sum (fun i _ => hder t ht i)).div_const _)
      ?_ (show b ∈ Icc a b from ⟨(hx 0).1.trans (hx 0).2,le_rfl⟩)
    intro t ht
    simp only [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : t < x i
    · have hmax : ∀ k, w t k ≤ w t i := fun k =>
        (min_le_right (x k) t).trans (min_eq_right hi.le).ge
      have hh := push_max dg hH (hw (Ico_subset_Icc_self ht)) hmax
      simp only [v,if_pos hi,mul_one]
      linarith
    · simp [v,hi]
  rwa [hw₁] at he

end CFMPA.Volume
