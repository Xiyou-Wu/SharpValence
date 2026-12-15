import Lean_Code.Proofs.Global.Angle
import Lean_Code.Proofs.Hessian.Gram
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Port the permutation method of CFMP8.Jacobian, replacing the bounded
box hypothesis throughout by the exact ordinary condition. -/
noncomputable section
namespace CFMPA.Hessian
open CFMP7 CFMP7.Cell CFMPA.Global Real Set Filter Topology

theorem sh_pos {x : ℝ} (h : 0 < x) : 0 < sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

theorem ch_ge (x : ℝ) : 1 ≤ cosh x := by
  nlinarith only [Real.cosh_pos x, Real.sinh_sq x, sq_nonneg (sinh x)]

theorem ch_gt {x : ℝ} (h : 0 < x) : 1 < cosh x := by
  nlinarith only [Real.cosh_pos x, Real.sinh_sq x, sq_pos_of_pos (sh_pos h)]

theorem sh_deriv (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  have hn := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
  rw [show sinh = (fun t : ℝ => (exp t - exp (-t)) / 2) from funext Real.sinh_eq,
    Real.cosh_eq]
  convert (((Real.hasDerivAt_exp x).sub hn).div_const 2) using 1
  ring

def domain : Set Six := { L | (∀ i, 0 < L i) ∧ (∀ i, angle L i ∈ Ioo 0 π) }

theorem angle_cont : Continuous angle := by
  apply continuous_pi
  intro i
  unfold angle
  dsimp only
  apply Gram.continuous_angle <;> first | exact fun _ => ch_ge _ | simp only [Real.cosh_eq]; fun_prop

theorem open_domain : IsOpen domain := by
  simp only [domain, setOf_and, setOf_forall]
  exact (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
    (continuous_apply i))).inter (isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage
      ((continuous_apply i).comp angle_cont)))

private abbrev Idx := Fin 6
private def base (i : Idx) : Idx → Idx := Slot.perm (Flags.pick i)
theorem base_zero : ∀ i, Slot.perm (Flags.pick i) 0 = i := by decide
private def orient (i : Idx) (s : Fin 4) : Idx → Idx :=
  let v := base i
  ![v, ![i,v 2,v 1,v 4,v 3,v 5], ![i,v 3,v 4,v 1,v 2,v 5],
    ![i,v 4,v 3,v 2,v 1,v 5]] s

private def entry (L : Six) (i j k l m n : Idx) :=
  Gram.angle (cosh (L i)) (cosh (L j)) (cosh (L k)) (cosh (L l)) (cosh (L m)) (cosh (L n))

private theorem base_eq (L : Six) (i : Idx) :
    angle L i = entry L i (base i 1) (base i 2) (base i 3) (base i 4) (base i 5) := by
  unfold angle
  dsimp only
  rw [base_zero]
  rfl

private theorem orient_eq (L : Six) (i : Idx) (s : Fin 4) :
    angle L i = entry L i (orient i s 1) (orient i s 2) (orient i s 3)
      (orient i s 4) (orient i s 5) := by
  rw [base_eq]
  unfold entry
  fin_cases s
  · rfl
  · exact (Gram.angle_swap_opp _ _ _ _ _ _).symm
  · exact (Gram.angle_swap_root _ _ _ _ _ _).symm
  · exact ((Gram.angle_swap_root _ _ _ _ _ _).trans (Gram.angle_swap_opp _ _ _ _ _ _)).symm

theorem delta_of_angle {a b c d e f : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (h : Gram.angle a b c d e f ∈ Ioo 0 π) :
    0 < Gram.delta a b c d e f := by
  have hq := mul_pos (Gram.face_pos ha.le hb hd) (Gram.face_pos ha.le hc he)
  have h1 := (lt_div_iff₀ (sqrt_pos.mpr hq)).mp (Real.arccos_lt_pi.mp h.2)
  have h2 := (div_lt_iff₀ (sqrt_pos.mpr hq)).mp (Real.arccos_pos.mp h.1)
  have hp : 0 < Gram.face a b d * Gram.face a c e - Gram.num a b c d e f ^ 2 := by
    nlinarith only [sq_sqrt hq.le, mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  rw [Gram.gram] at hp
  exact pos_of_mul_pos_right hp (by nlinarith : 0 ≤ a^2-1)

private theorem entry_smooth (L : Six) (i j k l m n : Idx)
    (h : entry L i j k l m n ∈ Ioo 0 π) :
    ContDiffAt ℝ 1 (fun M => entry M i j k l m n) L := by
  have hq := mul_pos (Gram.face_pos (ch_ge (L i)) (ch_ge (L j))
    (ch_ge (L l))) (Gram.face_pos (ch_ge (L i)) (ch_ge (L k))
    (ch_ge (L m)))
  let num := fun R : Six => Gram.num (cosh (R i)) (cosh (R j)) (cosh (R k))
    (cosh (R l)) (cosh (R m)) (cosh (R n))
  let den := fun R : Six => Gram.face (cosh (R i)) (cosh (R j)) (cosh (R l)) *
    Gram.face (cosh (R i)) (cosh (R k)) (cosh (R m))
  have dn : ContDiffAt ℝ 1 num L := by unfold num Gram.num; simp only [Real.cosh_eq]; fun_prop
  have dq : ContDiffAt ℝ 1 den L := by unfold den Gram.face; simp only [Real.cosh_eq]; fun_prop
  exact (Real.contDiffAt_arccos (Real.arccos_lt_pi.mp h.2).ne'
    (Real.arccos_pos.mp h.1).ne).comp L (dn.div (dq.sqrt hq.ne') (sqrt_pos.mpr hq).ne')

theorem smooth (L : Six) (ht : ∀ i, angle L i ∈ Ioo 0 π) :
    ContDiffAt ℝ 1 angle L := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [base_eq]
  exact entry_smooth L i _ _ _ _ _ (by rw [← base_eq]; exact ht i)

theorem block_diff (L : Six) (ht : ∀ i, angle L i ∈ Ioo 0 π) :
    DifferentiableAt ℝ angle L := (smooth L ht).differentiableAt (by norm_num)

private theorem update_deriv (L : Six) (j : Idx) :
    HasDerivAt (fun x : ℝ => Function.update L j x) (Pi.single j 1 : Six) (L j) := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases e : i = j
  · subst i
    simpa using hasDerivAt_id' (L j)
  · simpa [Function.update_of_ne e, Pi.single_eq_of_ne e] using
      hasDerivAt_const (L j) (L i)

private theorem partial_entry (L : Six) (hd : DifferentiableAt ℝ angle L)
    (i j : Idx) :
    deriv (fun x : ℝ => angle (Function.update L j x) i) (L j) =
    fderiv ℝ angle L (Pi.single j 1) i := by
  have h : HasFDerivAt angle (fderiv ℝ angle L) (Function.update L j (L j)) := by
    simpa using hd.hasFDerivAt
  exact (hasDerivAt_pi.mp (h.comp_hasDerivAt (L j) (update_deriv L j)) i).deriv

private def Side (i j k l m n : Idx) : Prop :=
  ∃ s : Fin 4, orient i s 1 = j ∧ orient i s 2 = k ∧ orient i s 3 = l ∧
    orient i s 4 = m ∧ orient i s 5 = n

private instance (i j k l m n : Idx) : Decidable (Side i j k l m n) := by
  unfold Side
  infer_instance

private theorem side_eq (L : Six) {i j k l m n : Idx} (hx : Side i j k l m n) :
    angle L i = entry L i j k l m n := by
  obtain ⟨s,rfl,rfl,rfl,rfl,rfl⟩ := hx
  exact orient_eq L i s

private def DisjointSlots (i j k l m n : Idx) : Prop :=
  i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ m ≠ i ∧ m ≠ j ∧ n ≠ i ∧ n ≠ j
private instance (i j k l m n : Idx) : Decidable (DisjointSlots i j k l m n) := by
  unfold DisjointSlots
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem all_slots : ∀ i j : Idx, i ≠ j →
    ∃ s : Fin 4, let p := orient i s
    (p 1 = j ∧ DisjointSlots i j (p 2) (p 3) (p 4) (p 5) ∧
      Side j i (p 2) (p 3) (p 5) (p 4)) ∨
    (p 5 = j ∧ DisjointSlots i j (p 1) (p 2) (p 3) (p 4) ∧
      Side j (p 1) (p 3) (p 2) (p 4) i) := by
  decide



private theorem ordered_symm (L : Six) (hL : ∀ i, angle L i ∈ Ioo 0 π)
    (hp : ∀ i, 0 < L i) {i j k l m n : Idx} (ds : DisjointSlots i j k l m n)
    (hs : (Side i j k l m n ∧ Side j i k l n m) ∨
      (Side i k l m n j ∧ Side j k m l n i)) :
    deriv (fun x : ℝ => angle (Function.update L j x) i) (L j) =
    deriv (fun x : ℝ => angle (Function.update L i x) j) (L i) := by
  obtain ⟨ij,ki,kj,li,lj,mi,mj,ni,nj⟩ := ds
  have H (r : Idx) := ch_ge (L r)
  rcases hs with ⟨si,sj⟩ | ⟨si,sj⟩
  · simp only [side_eq _ si,side_eq _ sj,entry, Function.update_self,
      Function.update_of_ne ij,Function.update_of_ne ij.symm,
      Function.update_of_ne ki, Function.update_of_ne kj,
      Function.update_of_ne li, Function.update_of_ne lj,
      Function.update_of_ne mi, Function.update_of_ne mj,
      Function.update_of_ne ni, Function.update_of_ne nj]
    exact Gram.jacobian_adj (hp i) (hp j) (H k) (H l) (H m) (H n)
      (delta_of_angle (ch_gt (hp i)) (H j) (H k) (H l) (H m) (by have h := hL i; rw [side_eq L si] at h; exact h))
  · simp only [side_eq _ si,side_eq _ sj,entry, Function.update_self,
      Function.update_of_ne ij,Function.update_of_ne ij.symm,
      Function.update_of_ne ki, Function.update_of_ne kj,
      Function.update_of_ne li, Function.update_of_ne lj,
      Function.update_of_ne mi, Function.update_of_ne mj,
      Function.update_of_ne ni, Function.update_of_ne nj]
    exact Gram.jacobian_opp (hp i) (hp j) (H k) (H l) (H m) (H n)
      (delta_of_angle (ch_gt (hp i)) (H k) (H l) (H m) (H n) (by have h := hL i; rw [side_eq L si] at h; exact h))

theorem block_symm_entry (L : Six) (hL : ∀ i, angle L i ∈ Ioo 0 π)
    (hp : ∀ i, 0 < L i) (i j : Fin 6) :
    fderiv ℝ angle L (Pi.single j 1) i = fderiv ℝ angle L (Pi.single i 1) j := by
  by_cases ij : i = j
  · rw [ij]
  have hd := block_diff L hL
  rw [← partial_entry L hd, ← partial_entry L hd]
  obtain ⟨s,h⟩ := all_slots i j ij
  rcases h with ⟨eq,ds,sj⟩ | ⟨eq,ds,sj⟩
  · exact ordered_symm L hL hp ds (.inl ⟨⟨s,eq,rfl,rfl,rfl,rfl⟩,sj⟩)
  · exact ordered_symm L hL hp ds (.inr ⟨⟨s,rfl,rfl,rfl,rfl,eq⟩,sj⟩)

end CFMPA.Hessian
