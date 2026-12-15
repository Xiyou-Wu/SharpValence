import Lean_Code.Foundations.Descent.WalledLimit
import Lean_Code.Foundations.Descent.WallSeparation

/-! Disjoint complete supporting planes determine outward normals with
future-pointing pair sums. The argument includes asymptotic pairs. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Set

private theorem future (x : H) (v : V4) (hv : lorentz v v ≤ 0)
    (hx : lorentz v x.val < 0) : 0 < v 0 := by
  have he : 2*v 0*x.val 0*(-lorentz v x.val) + x.val 0^2*lorentz v v - v 0^2 =
      (v 0*x.val 1-x.val 0*v 1)^2 + (v 0*x.val 2-x.val 0*v 2)^2 +
      (v 0*x.val 3-x.val 0*v 3)^2 := by
    have hu := x.property.1
    unfold lorentz at *
    linear_combination -(v 0)^2*hu
  have ha : v 0 ≠ 0 := by
    intro e
    unfold lorentz at hv hx
    rw [e] at hx hv
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    simp [h1,h2,h3] at hx
  by_contra! h
  have hl := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) h)
      x.property.2.le) (neg_nonneg.mpr hx.le)
  linarith only [he,hl,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x.val 0)) hv,sq_pos_of_ne_zero ha,
    sq_nonneg (v 0*x.val 1-x.val 0*v 1),sq_nonneg (v 0*x.val 2-x.val 0*v 2),
    sq_nonneg (v 0*x.val 3-x.val 0*v 3)]

theorem supports {I : Type} (n : I → V4) (hn : ∀ i, lorentz (n i) (n i) = 1)
    (dis : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))))
    (inc : ∀ i, plane (n i) ⊆ wallRegion n) : WallNormals n := by
  refine ⟨hn,fun i j ne => ?_⟩
  have hd := separated_normals (hn i) (hn j) (dis ne)
    (fun _ hx => inc i hx j) (fun _ hy => inc j hy i)
  obtain ⟨x,hx⟩ := plane_point (hn i)
  have he : lorentz x.val (n j) < 0 :=
    (inc i hx j).lt_of_ne (fun h => disjoint_left.mp (dis ne) hx h)
  refine ⟨hd,future x (n i+n j) ?_ ?_⟩
  · rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,lorentz_add,lorentz_add,
      hn,hn,lorentz_swap (n j) (n i)]
    linarith
  change lorentz x.val (n i) = 0 at hx
  rw [lorentz_add,lorentz_swap (n i) _,lorentz_swap (n j) _,hx,zero_add]
  exact he

end CFMPA.Development
