import Lean_Code.Proofs.Family.Iso
import Lean_Code.Proofs.Global.Potential
import Lean_Code.Foundations.Geometry.SlotWidth

/-! R2 Proposition 11.1. The extended angle field and the radial
covolume integral are equivariant under every permutation of the
four vertex labels, without any condition of ordinariness. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Cell CFMPA.Global
abbrev VPerm := Equiv.Perm (Fin 4)

def width (x : Six) (a : VPerm) : ℝ :=
  let f := fun i j => Real.cosh (x (Glue.index (a i) (a j)))
  Gram.angle (f 0 1) (f 0 2) (f 0 3) (f 1 2) (f 1 3) (f 2 3)

theorem width_same (x : Six) {a b : VPerm}
    (h : Glue.index (a 0) (a 1) = Glue.index (b 0) (b 1)) :
    width x a = width x b := by
  unfold width
  dsimp only
  rcases Frame.Orbit.order_pair h with ⟨⟨h0,h1⟩|⟨h0,h1⟩,⟨h2,h3⟩|⟨h2,h3⟩⟩ <;> rw [h0,h1,h2,h3]
  · rw [Glue.index_symm (b 3) (b 2),Gram.angle_swap_opp]
  · rw [Glue.index_symm (b 1) (b 0),Gram.angle_swap_root]
  · rw [Glue.index_symm (b 1) (b 0),Glue.index_symm (b 3) (b 2),
      Gram.angle_swap_root,Gram.angle_swap_opp]

def frame (i : Fin 6) : VPerm := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick i))

theorem frame_index (i : Fin 6) :
    Glue.index (frame i 0) (frame i 1) = i :=
  (by decide : ∀ i, Glue.index (Slot.order (Flags.pick i) 0)
    (Slot.order (Flags.pick i) 1) = i) i

theorem angle_width (x : Six) (i : Fin 6) : angle x i = width x (frame i) := by
  have H (j : Fin 6) : Slot.perm (Flags.pick i) j =
      Glue.index (frame i (Slot.endpoints j).1) (frame i (Slot.endpoints j).2) :=
    (by decide : ∀ i j, Slot.perm (Flags.pick i) j =
      Glue.index (Slot.order (Flags.pick i) (Slot.endpoints j).1)
        (Slot.order (Flags.pick i) (Slot.endpoints j).2)) i j
  simp only [angle,H]
  rfl

theorem angle_perm (x : Six) (g : VPerm) (i : Fin 6) :
    angle (x ∘ permSlot g) i = angle x (permSlot g i) := by
  rw [angle_width,angle_width]
  have K : ∀ a b : Fin 4, a ≠ b → permSlot g (Glue.index (frame i a) (frame i b)) =
      Glue.index (g (frame i a)) (g (frame i b)) :=
    fun a b ne => permSlot_index g _ _ ((frame i).injective.ne ne)
  calc
    _ = width x ((frame i).trans g) := by
      simp only [width,Function.comp_apply,K 0 1 (by decide),K 0 2 (by decide),
        K 0 3 (by decide),K 1 2 (by decide),K 1 3 (by decide),K 2 3 (by decide),
        Equiv.trans_apply]
    _ = _ := width_same x (by
      rw [frame_index,Equiv.trans_apply,Equiv.trans_apply,← K 0 1 (by decide),frame_index])

theorem eval_perm (x v : Six) (g : VPerm) :
    evalAngle (x ∘ permSlot g) (v ∘ permSlot g) = evalAngle x v := by
  simp only [evalAngle,angle_perm,Function.comp_apply]
  exact Equiv.sum_comp (slotPerm g) (fun i => v i * angle x i)

theorem work_perm (x v : Six) (g : VPerm) :
    work (x ∘ permSlot g) (v ∘ permSlot g) = work x v := by
  unfold work
  apply intervalIntegral.integral_congr
  intro t _
  exact eval_perm (x + t • v) v g

theorem cov_perm (b : ℝ) (x : Six) (g : VPerm) : cov b (x ∘ permSlot g) = cov b x := by
  exact congrArg (fun z => z - work 1 (0 - 1) + b) (work_perm 1 (x - 1) g)

end CFMPA.Family
