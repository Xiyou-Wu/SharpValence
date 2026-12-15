import Lean_Code.Proofs.Volume.Local
import Lean_Code.Proofs.Hessian.Cube

noncomputable section
namespace CFMPA.Volume
open Real Set

def angleZ (x : Six) : Six := fun i => Real.arccos (cOf (x i))

def G (i : I) (x : Six) : ℝ :=
  -(Hessian.invLength (angleZ x) i) * ((x i / 2) / Real.sin (angleZ x i))

def GramMixedAt (b : ℝ) (H : I → I → Six → ℝ) : Prop :=
  ∀ x ∈ Box baseZ b, ∀ i j, Extreme x i j →
    ∃ r : Equiv.Perm I, (∀ l m, (r l).val + (r m).val = 5 ↔ l.val + m.val = 5) ∧ r 0 = j ∧
      let c := fun l => cOf (x (r l))
      let d := detC (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
      if i.val + j.val = 5 then r 5 = i ∧ H i j x = -(√(c 0*c 5)/√d)
      else r 1 = i ∧ H i j x = √(c 0*c 1)/√d * cof (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

theorem cOf_lt {b s : ℝ} (hb : b < 2) (hs : s ∈ Icc baseZ b) : cOf s < 1 := by
  have hp := baseZ_pos.trans_le hs.1
  have hu := hs.2.trans_lt hb
  unfold cOf
  nlinarith

theorem angleZ_mem {b : ℝ} (hb : b < 2) {x : Six} (hx : x ∈ Box baseZ b) :
    angleZ x ∈ Hessian.cube := by
  intro i
  have hu := cOf_lt hb (hx i)
  have hl := (cOf_bounds (show x i ∈ Icc baseZ 2 from ⟨(hx i).1,(hx i).2.trans hb.le⟩)).1
  refine ⟨arccos_pos.mpr hu,?_⟩
  by_contra! h
  have hh := cos_le_cos_of_nonneg_of_le_pi (by positivity) (arccos_le_pi _) h
  rw [cos_arccos (by linarith) hu.le,cos_pi_div_three] at hh
  linarith

end CFMPA.Volume
