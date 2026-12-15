import Lean_Code.Proofs.Sharp.Parabolic
import Lean_Code.Proofs.Hessian.DirDisk

/-! Distinct bisectors cannot share a nontrivial segment. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set

theorem form_proportional {x y : XY} {l m : Form}
    (hne : x ≠ y) (hx : l x = 0) (hy : l y = 0) (hu : m x = 0) (hv : m y = 0)
    (u v : XY) : l u * m v = m u * l v := by
  simp only [Form.eval] at hx hy hu hv
  have hd : l.a*m.b - l.b*m.a = 0 := by
    rcases ne_or_eq x.1 y.1 with h|h
    · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination m.b * hx - m.b * hy - l.b * hu + l.b * hv
    have hh : x.2 ≠ y.2 := fun he => hne (Prod.ext h he)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
    linear_combination -m.a*hx + m.a*hy + l.a*hu - l.a*hv
  have H (L : Form) (z : XY) (he : L x = 0) :
      L z = L.a*(z.1-x.1) + L.b*(z.2-x.2) := by
    unfold Form.eval at *
    linarith
  rw [H _ _ hx,H _ _ hu,H _ _ hu,H _ _ hx]
  linear_combination ((u.1-x.1)*(v.2-x.2) - (u.2-x.2)*(v.1-x.1))*hd

theorem distinct_bisectors {o q r : H} (hq : q ≠ o) (hr : r ≠ o) (hqr : q ≠ r)
    {x y : XY} (hne : x ≠ y) (hx : bisect o q x = 0) (hy : bisect o q y = 0)
    (hu : bisect o r x = 0) : bisect o r y ≠ 0 := by
  intro hv
  have he (z : H) : (1 - D o q)*(D z o-D z r) = (1-D o r)*(D z o-D z q) := by
    have H := form_proportional hne hx hy hu hv (liftK o) (liftK z)
    simp only [bisect_eval,D_self] at H
    apply mul_left_cancel₀ (show 2*o.val.2*(2*z.val.2) ≠ 0 by
      have := o.property; have := z.property; positivity)
    linear_combination H
  have H := he q
  have H' := he r
  rw [D_self,D_symm q o] at H
  rw [D_self,D_symm r o,D_symm r q] at H'
  have e : (D o q - 1) * ((D o r - 1) - (D o q - 1) + (D q r - 1)) = 0 := by
    linear_combination H
  have e' : (D o r - 1) * ((D o q - 1) - (D o r - 1) + (D q r - 1)) = 0 := by
    linear_combination -H'
  have eq := (mul_eq_zero.mp e).resolve_left (sub_pos.mpr (D_gt hq.symm)).ne'
  have er := (mul_eq_zero.mp e').resolve_left (sub_pos.mpr (D_gt hr.symm)).ne'
  linarith [D_gt hqr]

theorem fan_nondegenerate {o x y : XY} {l : Form}
    (hne : x ≠ y) (ho : l o < 0) (hx : l x = 0) (hy : l y = 0) :
    det (x - o) (y - o) ≠ 0 := by
  simp only [det,Prod.fst_sub,Prod.snd_sub]
  intro h
  simp only [Form.eval] at ho hx hy
  apply hne
  apply Prod.ext
  · apply (mul_left_cancel₀ ho.ne)
    linear_combination -l.b * h - (y.1-o.1)*hx + (x.1-o.1)*hy
  · apply (mul_left_cancel₀ ho.ne)
    linear_combination l.a * h - (y.2-o.2)*hx + (x.2-o.2)*hy

end CFMPA.Dir
