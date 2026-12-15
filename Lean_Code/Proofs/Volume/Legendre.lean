import Lean_Code.Proofs.Volume.Coordinates
import Lean_Code.Proofs.Volume.Qua
import Lean_Code.Proofs.Global.Potential
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! R2 §10, Schläfli derivative for the Legendre transform of the actual
extended angle primitive. The additive normalization v is arbitrary. -/
noncomputable section
namespace CFMPA.Volume
open Real Set CFMPA.Global

def F (v : ℝ) (x : Six) :=
  let β := angleZ x
  let L := Hessian.invLength β
  (∑ i, L i * β i) - cov (2*v) L

theorem cube_of_pos7 {β : Six} (hp : Pos7 β) : β ∈ Hessian.cube :=
  fun i => ⟨(hp i).1, (hp i).2.trans_lt (by linarith [pi_pos])⟩

theorem angleZ_z {β : Six} (hp : Pos7 β) : angleZ (z ∘ β) = β := by
  funext i
  have hm : β i ∈ range7 := ⟨(hp i).1.le,(hp i).2⟩
  rw [angleZ,Function.comp_apply,cOf_z hm,arccos_cos hm.1
    (by linarith [hm.2,pi_pos])]

theorem legendre_value (v : ℝ) (β : Six) (hp : Pos7 β) :
    (∀ i, 0 < Hessian.invLength β i) ∧ angle (Hessian.invLength β) = β ∧
    obj (cov (2*v)) β (Hessian.invLength β) = vol (F v) β := by
  have hb := cube_of_pos7 hp
  refine ⟨Hessian.invLength_pos hb,Hessian.invLength_right hb,?_⟩
  simp only [obj,vol,F,angleZ_z hp]
  ring

theorem inv_diag (t : ℝ) (i j : I) : Hessian.invLength (diag t) i = Hessian.invLength (diag t) j := by
  have he (k : I) : recover (diag t) k =
      law (law (cos t) (cos t) (cos t)) (law (cos t) (cos t) (cos t))
        (law (cos t) (cos t) (cos t)) := rfl
  exact congrArg Real.arcosh ((he i).trans (he j).symm)

theorem G_diag (t : ℝ) (i j : I) : G i (diag t) = G j (diag t) := by
  unfold G
  have he : angleZ (diag t) = diag (arccos (cOf t)) := rfl
  rw [he,inv_diag _ i j]
  rfl

theorem continuous_angleZ : Continuous angleZ := by
  unfold angleZ cOf
  fun_prop

theorem angleZ_deriv {b : ℝ} (hb : b < 2) {s : ℝ} (hs : s ∈ Icc baseZ b) :
    HasDerivAt (fun r => arccos (cOf r)) (-(s / 2 / sin (arccos (cOf s)))) s := by
  have hu := cOf_lt hb hs
  have hl := (cOf_bounds (show s ∈ Icc baseZ 2 from ⟨hs.1,hs.2.trans hb.le⟩)).1
  have hd : HasDerivAt cOf (s/2) s := by
    unfold cOf
    convert (((hasDerivAt_id' s).div_const 2).pow 2) using 1
    norm_num
    ring
  rw [sin_arccos]
  convert (hasDerivAt_arccos (by linarith : cOf s ≠ -1) hu.ne).comp s hd using 1
  ring

theorem D_F (v : ℝ) {b : ℝ} (hb : b < 2) : DAlong baseZ b (F v) G := by
  have hL : ContinuousOn (fun x => Hessian.invLength (angleZ x)) (Box baseZ b) :=
    fun x hx => ((Hessian.invLength_analytic (angleZ_mem hb hx)).continuousAt.comp
      continuous_angleZ.continuousAt).continuousWithinAt
  constructor
  · exact (continuousOn_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp_continuousOn hL).mul
      (((continuous_apply i).comp continuous_angleZ).continuousOn))).sub
      ((cov_cont (2*v)).comp_continuousOn hL)
  intro x t w hx hw
  let β (s : ℝ) := angleZ (x s)
  let L (s : ℝ) := Hessian.invLength (β s)
  let u : Six := fun i => -(x t i / 2 / sin (β t i)) * w i
  have hβ : HasDerivWithinAt β u (Ici t) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact HasDerivAt.comp_hasDerivWithinAt (h:=fun s => x s i) (h₂:=fun r => arccos (cOf r)) t (angleZ_deriv hb (hx i)) (hw i)
  have hc : β t ∈ Hessian.cube := angleZ_mem hb hx
  let l := fderiv ℝ Hessian.invLength (β t) u
  have hder : HasDerivWithinAt L l (Ici t) t :=
    (Hessian.invLength_analytic hc).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t hβ
  have h₀ : HasDerivWithinAt (fun s => ∑ i, L s i * β s i)
      (∑ i, (l i * β t i + L t i * u i)) (Ici t) t :=
    HasDerivWithinAt.fun_sum (fun i _ =>
      (hasDerivWithinAt_pi.mp hder i).mul (hasDerivWithinAt_pi.mp hβ i))
  have h₁ := (cov_deriv (2*v) _ (Hessian.invLength_pos hc)).comp_hasDerivWithinAt t hder
  convert h₀.sub h₁ using 1
  rw [angleForm_apply,Hessian.invLength_right hc,Finset.sum_add_distrib,add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold G L u β
  ring

end CFMPA.Volume
