import Lean_Code.Foundations.Geometry.SeamFiber

noncomputable section
namespace CFMP7.Kernel
open Realization Spec

/-- Symmetric cuts at an arbitrary common fraction of each marked edge. -/
def cutoff (a : ℝ) (ha : 1/2 < a) (hb : a < 1) : Gram where
  g i j := if i = j then 1 else -(a / (1-a))
  diag i := by simp
  symm i j := by simp [eq_comm]
  off i j ne := by
    rw [if_neg ne,neg_lt_neg_iff,lt_div_iff₀ (by linarith : 0 < 1-a)]
    linarith

variable {a : ℝ} (ha : 1/2 < a) (hb : a < 1)
theorem cutoff_row (x : Vec) (i : Idx) :
    (1-a) * row (cutoff a ha hb) x i = x i - a*mass x := by
  have hn : 1-a ≠ 0 := by linarith
  calc
    _ = ∑ j, ((if j = i then x j else 0) - a*x j) := by
      rw [row,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp [cutoff]; ring
      simp only [cutoff,if_neg h,if_neg (Ne.symm h)]
      field_simp
      ring
    _ = _ := by simp [Finset.sum_sub_distrib,← Finset.mul_sum,mass]

theorem cutoff_block (x : Vec) : Block (cutoff a ha hb) x ↔
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, x i ≤ a := by
  have H (i : Idx) := cutoff_row ha hb x i
  have h : 0 < 1-a := by linarith
  constructor
  · intro hx
    refine ⟨hx.nonneg,hx.total,fun i => ?_⟩
    have e := H i
    rw [show mass x = 1 from hx.total] at e
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos h.le (hx.cut i)]
  · rintro ⟨hn,ht,hu⟩
    refine ⟨hn,ht,fun i => ?_⟩
    have e := H i
    rw [show mass x = 1 from ht] at e
    exact nonpos_of_mul_nonpos_right (by linarith only [e,hu i]) h

variable {T : Type} {P : Pairing T} {G : T → Gram}

theorem cutoff_compatible (P : Pairing T) :
    Compatible P (fun _ => cutoff a ha hb) := by
  intro t i j k _ _
  simp [cutoff]

theorem marked_cutoff (p : Compatible P G) :
    ∃ f : Glued p ≃ₜ Glued (cutoff_compatible ha hb P),
      (∀ x : Pieces G, f (Quot.mk (Seam p) x) =
        Quot.mk (Seam (cutoff_compatible ha hb P)) (overall G (fun _ => cutoff a ha hb) x)) ∧
      ∀ z, f z ∈ boundary (cutoff_compatible ha hb P) ↔ z ∈ boundary p := by
  refine ⟨gluedHomeomorph p (cutoff_compatible ha hb P),fun _ => rfl,?_⟩
  intro z
  induction z using Quot.inductionOn with
  | _ w =>
    obtain ⟨t,x⟩ := w
    change point (cutoff_compatible ha hb P) t (blockHomeomorph _ _ x) ∈ _ ↔
      point p t x ∈ _
    rw [point_boundary,point_boundary]
    exact exists_congr fun _ => change_cut_iff _ x.property

end CFMP7.Kernel
