import Lean_Code.Proofs.Descent.Rebase

/-! Codimension-two sections of the affine chart. The signed minors of
the two level gradients give the coordinate velocities of their line. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory

def cross (b d : Vec) : Param := ![
  grad b 1 * grad d 2 - grad b 2 * grad d 1,
  grad b 2 * grad d 0 - grad b 0 * grad d 2,
  grad b 0 * grad d 1 - grad b 1 * grad d 0]

theorem cross_rev (b d : Vec) (i : Fin 3) : cross d b i = -cross b d i := by
  fin_cases i <;> simp [cross] <;> ring

private theorem cross_diff01 {b d : Vec} {p q : Param} (hb : level b p = level b q)
    (hd : level d p = level d q) :
    cross b d 0 * (p 1 - q 1) = cross b d 1 * (p 0 - q 0) := by
  simp only [level_eq,Fin.sum_univ_succ] at hb hd
  change (grad b 1 * grad d 2 - grad b 2 * grad d 1) * _ =
    (grad b 2 * grad d 0 - grad b 0 * grad d 2) * _
  linear_combination (norm:=ring!) (grad d 2)*hb - (grad b 2)*hd

private theorem cross_diff12 {b d : Vec} {p q : Param} (hb : level b p = level b q)
    (hd : level d p = level d q) :
    cross b d 1 * (p 2 - q 2) = cross b d 2 * (p 1 - q 1) := by
  simp only [level_eq,Fin.sum_univ_succ] at hb hd
  change (grad b 2 * grad d 0 - grad b 0 * grad d 2) * _ =
    (grad b 0 * grad d 1 - grad b 1 * grad d 0) * _
  linear_combination (norm:=ring!) (grad d 0)*hb - (grad b 0)*hd

private theorem cross_diff20 {b d : Vec} {p q : Param} (hb : level b p = level b q)
    (hd : level d p = level d q) :
    cross b d 2 * (p 0 - q 0) = cross b d 0 * (p 2 - q 2) := by
  simp only [level_eq,Fin.sum_univ_succ] at hb hd
  change (grad b 0 * grad d 1 - grad b 1 * grad d 0) * _ =
    (grad b 1 * grad d 2 - grad b 2 * grad d 1) * _
  linear_combination (norm:=ring!) (grad d 1)*hb - (grad b 1)*hd

theorem cross_diff {b d : Vec} {p q : Param} (hb : level b p = level b q)
    (hd : level d p = level d q) (i j : Fin 3) :
    cross b d i * (p j - q j) = cross b d j * (p i - q i) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact cross_diff01 hb hd | exact (cross_diff01 hb hd).symm | exact cross_diff12 hb hd | exact (cross_diff12 hb hd).symm | exact cross_diff20 hb hd | exact (cross_diff20 hb hd).symm

def edgeChart (b d : Vec) (i : Fin 3) (f : ℝ → Param) :=
  cross b d i ≠ 0 ∧ ∀ t, f t i = t ∧ level b (f t) = 0 ∧ level d (f t) = 0

theorem chart_rev {b d : Vec} {i : Fin 3} {f : ℝ → Param} (h : edgeChart b d i f) :
    edgeChart d b i f := by
  refine ⟨by rw [cross_rev]; exact neg_ne_zero.mpr h.1,fun t => ?_⟩
  exact ⟨(h.2 t).1,(h.2 t).2.2,(h.2 t).2.1⟩

theorem chart_hit {b d : Vec} {i : Fin 3} {f : ℝ → Param} (h : edgeChart b d i f)
    {p : Param} (hb : level b p = 0) (hd : level d p = 0) : f (p i) = p := by
  funext j
  obtain ⟨hi,hb',hd'⟩ := h.2 (p i)
  have he := cross_diff (hb'.trans hb.symm) (hd'.trans hd.symm) i j
  rw [hi,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.1)

theorem chart_change {b d : Vec} {i j : Fin 3} {f g : ℝ → Param}
    (hf : edgeChart b d i f) (hg : edgeChart b d j g) (t : ℝ) :
    f t = g (cross b d j / cross b d i * t + f 0 j) := by
  obtain ⟨ht,hb,hd⟩ := hf.2 t
  obtain ⟨hz,hb',hd'⟩ := hf.2 0
  have he := cross_diff (hb.trans hb'.symm) (hd.trans hd'.symm) i j
  rw [ht,hz,sub_zero] at he
  have eq : cross b d j / cross b d i * t + f 0 j = f t j := by
    rw [← eq_sub_iff_add_eq,div_mul_eq_mul_div,div_eq_iff hf.1]
    linarith only [he]
  rw [eq,chart_hit hg hb hd]

theorem chart_integral_eq {b d : Vec} {i j : Fin 3} {f g : ℝ → Param}
    (hf : edgeChart b d i f) (hg : edgeChart b d j g) (u : Param → ℝ) :
    (∫ t, u (f t)) / |cross b d i| = (∫ t, u (g t)) / |cross b d j| := by
  have hi := hf.1
  have hj := hg.1
  rw [show (fun t => u (f t)) = (fun t => u (g (cross b d j / cross b d i * t + f 0 j))) from funext (fun t => congrArg u (chart_change hf hg t))]
  rw [affine_integral (fun t => u (g t)) _ _ (div_ne_zero hj hi),abs_div]
  field_simp

end CFMPA.Density.Flux
