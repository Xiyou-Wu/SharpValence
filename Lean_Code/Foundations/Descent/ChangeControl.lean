import Lean_Code.Foundations.Descent.UniformScalar

namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel
noncomputable section

namespace UniformScalar
variable {c : ℝ} {f g : Scalar}

theorem finite_sum (u : Idx → Scalar) (h : ∀ i, UniformScalar c (u i)) :
    UniformScalar c (fun A B x => ∑ i, u i A B x) := by
  simp only [Idx,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact (h 0).add ((h 1).add ((h 2).add (h 3)))

theorem gram_entry (Q : Realization.Gram → Realization.Gram → Realization.Gram)
    (hQ : ∀ A B, BoundedShape A c → BoundedShape B c → BoundedShape (Q A B) c)
    (i j : Idx) : UniformScalar c (fun A B _ => (Q A B).g i j) := by
  refine ⟨32,by norm_num,?_⟩
  intro A B a b x y hx hy
  refine ⟨?_,by rw [sub_self,abs_zero];positivity⟩
  by_cases ne : i = j
  · subst j;norm_num [(Q A B).diag]
  · exact abs_le.mpr ⟨(hQ A B a b i j ne).1,by linarith [(Q A B).off i j ne]⟩

theorem scalar_mass : UniformScalar c (fun _ _ x => mass x) :=
  finite_sum (fun i _ _ x => x i) coord

theorem scalar_excess (i : Idx) : UniformScalar c (fun _ _ x => excess x i) :=
  ((const 2).mul (coord i)).sub scalar_mass

theorem scalar_width (Q : Realization.Gram → Realization.Gram → Realization.Gram)
    (hQ : ∀ A B, BoundedShape A c → BoundedShape B c → BoundedShape (Q A B) c)
    (i : Idx) : UniformScalar c (fun A B x => width (Q A B) x i) :=
  (scalar_excess i).sub (finite_sum _ (fun j => (coord j).mul (gram_entry Q hQ i j)))

theorem width_low (hc : 0 < c) {A : Realization.Gram} (h : BoundedShape A c)
    {x : Vec} (hx : Block A x) (i : Idx) : c/33 ≤ width A x i := by
  have he := row_bounds h hx i
  have hi : 33*x i ≤ 32 := by linarith [hx.cut i,he.1]
  rw [width,excess,mass,hx.total]
  nlinarith [he.2]

theorem scalar_raw (hc : 0 < c) (i : Idx) :
    UniformScalar c (fun A B x => raw A B x i) := by
  have h := (scalar_excess (c := c) i).max_zero
  have b := scalar_width (c := c) (fun _ B => B) (fun _ _ _ a => a) i
  have a := (scalar_width (c := c) (fun A _ => A) (fun _ _ a _ => a) i).inv
    (by positivity : 0 < c/33) (fun _ _ a _ _ hx => width_low hc a hx i)
  simpa only [raw,div_eq_mul_inv] using ((coord i).sub h).add (h.mul (b.mul a))

theorem mass_low {A B : Realization.Gram} (h : BoundedShape A c) {x : Vec} (hx : Block A x) :
    1/33 ≤ mass (raw A B x) := by
  have ht : mass x = 1 := hx.total
  by_cases hdom : ∃ i, 0 < excess x i
  · obtain ⟨i,hi⟩ := hdom
    have eq (j : Idx) (hj : j ≠ i) : raw A B x j = x j :=
      raw_fixed A B (other_small hx.nonneg hi hj)
    linarith [mass_change eq,(row_bounds h hx i).1,hx.cut i,(raw_facts B hx).1 i]
  · push Not at hdom
    rw [show raw A B x = x from funext fun i => raw_fixed A B (hdom i),ht]
    norm_num

theorem scalar_change (hc : 0 < c) (i : Idx) :
    UniformScalar c (fun A B x => changeBlock A B x i) := by
  have h := (finite_sum (fun i A B x => raw A B x i) (scalar_raw hc)).inv
    (by norm_num : (0:ℝ) < 1/33) (fun _ _ a _ _ hx => mass_low a hx)
  exact h.mul (scalar_raw hc i)

end UniformScalar

theorem change_lipschitz {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ A B, BoundedShape A c → BoundedShape B c →
      ∀ x y, Block A x → Block A y →
        dist (changeBlock A B x) (changeBlock A B y) ≤ M * dist x y := by
  choose M hM h using UniformScalar.scalar_change hc
  have hp : 0 < ∑ i, M i :=
    Finset.sum_pos (fun i _ => hM i) Finset.univ_nonempty
  refine ⟨_,hp,?_⟩
  intro A B a b x y hx hy
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact (h i A B a b x y hx hy).2.trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M) (fun j _ => (hM j).le)
      (Finset.mem_univ _)) dist_nonneg)

end
end CFMP7.Descent.Rigidity
