import Lean_Code.Foundations.Geometry.TopOrient

noncomputable section
namespace CFMP7.TopOrient
open Realization Kernel Set Equiv Matrix Spec.Orientation

def reflect (idx : Idx) (pt : Model) : Model :=
  ⟨pt.val ᵥ* transition idx 1, (transition_mass _ _ _).trans pt.property⟩

theorem reflect_apply (idx : Idx) (pt : Model) (coord : Idx) :
    (reflect idx pt).val coord =
      if idx = coord then -pt.val idx else pt.val coord + 2/3 * pt.val idx :=
  transition_apply idx 1 _ coord

theorem reflect_inv (idx : Idx) : Function.Involutive (reflect idx) := by
  intro pt
  apply Subtype.ext
  funext coord
  simp only [reflect_apply, if_true]
  split
  · subst coord; ring
  · ring

theorem coord_cont (coord : Idx) : Continuous (fun pt : Model => pt.val coord) :=
  (continuous_apply coord).comp continuous_subtype_val

theorem reflect_cont (idx : Idx) : Continuous (reflect idx) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro coord
  change Continuous (fun pt : Model => (reflect idx pt).val coord)
  simp only [reflect_apply]
  split_ifs
  · exact (coord_cont idx).neg
  · exact (coord_cont coord).add (continuous_const.mul (coord_cont idx))

def across (idx : Idx) (perm : Perm Idx) : Model ≃ₜ Model :=
  (show Model ≃ₜ Model from ⟨⟨reflect idx, reflect idx, reflect_inv idx, reflect_inv idx⟩,
    reflect_cont idx, reflect_cont idx⟩).trans (relabel perm)

theorem across_val (idx : Idx) (perm : Perm Idx) (pt : Model) :
    (across idx perm pt).val = pt.val ᵥ* transition idx perm := by
  funext coord
  obtain ⟨other, rfl⟩ := perm.surjective coord
  change move perm (reflect idx pt).val (perm other) = _
  rw [move_at, reflect_apply, transition_apply]

theorem across_normal (idx : Idx) (perm : Perm Idx) (pt : Model) :
    (across idx perm pt).val (perm idx) = -pt.val idx := by
  rw [across_val, transition_apply, if_pos rfl]

private def swing (idx aux : Idx) (time : ℝ) (pt : Model) : Model :=
  let delta := (1+time) * pt.val idx - (1-time) * pt.val aux
  ⟨fun coord => pt.val coord + (if coord = aux then delta else 0) -
      (if coord = idx then delta else 0), by
    simp only [mass, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simpa using pt.property⟩

private def fan (idx aux : Idx) (time : ℝ) (pt : Model) : Model :=
  ⟨fun coord => pt.val coord + 2/3*time*pt.val idx +
      (if coord = aux then 2*(1-time)*pt.val idx else 0) -
      (if coord = idx then (2+2/3*time)*pt.val idx else 0), by
    have total := pt.property
    unfold mass at *
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, total, Idx]
    ring⟩

variable {idx aux : Idx}

private theorem swing_inv (ne : idx ≠ aux) (time : ℝ) : Function.Involutive (swing idx aux time) := by
  intro pt
  apply Subtype.ext
  funext coord
  simp [swing, ne, ne.symm]
  split_ifs <;> ring

private theorem fan_inv (ne : idx ≠ aux) (time : ℝ) : Function.Involutive (fan idx aux time) := by
  intro pt
  apply Subtype.ext
  funext coord
  simp [fan, ne]
  split_ifs <;> ring

private theorem swing_zero (ne : idx ≠ aux) : swing idx aux 0 = ⇑(relabel (swap idx aux)) := by
  funext pt
  apply Subtype.ext
  funext coord
  change (swing idx aux 0 pt).val coord = pt.val ((swap idx aux).symm coord)
  by_cases first : coord = idx
  · subst coord
    simp [swing, ne]
  by_cases second : coord = aux
  · subst coord
    simp [swing, ne.symm]
  simp [swing, first, second, swap_apply_of_ne_of_ne first second]

private theorem swing_one : swing idx aux 1 = fan idx aux 0 := by
  funext pt
  apply Subtype.ext
  funext coord
  norm_num [swing, fan]

private theorem fan_one : fan idx aux 1 = reflect idx := by
  funext pt
  apply Subtype.ext
  funext coord
  rw [reflect_apply]
  by_cases same : idx = coord
  · subst coord
    simp [fan]
    ring
  simp [fan, same, Ne.symm same]

private theorem joint_coord (coord : Idx) : Continuous (fun pair : ℝ × Model => pair.2.val coord) :=
  (coord_cont coord).comp continuous_snd

namespace Orientation
variable {Space : Type} [TopologicalSpace Space] (orient : Orientation Space)
  {func : Model → Space} {domain : Set Model} {pt : Model}

private theorem deform_swap (valid : Chart func domain) (mem : pt ∈ domain) (ne : idx ≠ aux) :
    orient.sign (func ∘ relabel (swap idx aux)) (relabel (swap idx aux) pt) =
    orient.sign (func ∘ reflect idx) (reflect idx pt) := by
  have first := orient.deform valid mem (swing idx aux) (by
    unfold Function.uncurry swing
    apply Continuous.subtype_mk
    apply continuous_pi
    intro coord
    have delta := ((continuous_const (y := (1 : ℝ)) |>.add continuous_fst).mul (joint_coord idx)).sub
      (((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul (joint_coord aux))
    apply Continuous.sub
    · apply (joint_coord coord).add
      split_ifs <;> first | exact delta | exact continuous_const
    · split_ifs <;> first | exact delta | exact continuous_const)
    (swing_inv ne)
  have second := orient.deform valid mem (fan idx aux) (by
    unfold Function.uncurry fan
    apply Continuous.subtype_mk
    apply continuous_pi
    intro coord
    apply Continuous.sub
    · apply ((joint_coord coord).add ((continuous_const.mul continuous_fst).mul (joint_coord idx))).add
      split_ifs
      · exact (continuous_const.mul (continuous_const.sub continuous_fst)).mul (joint_coord idx)
      · exact continuous_const
    · split_ifs
      · exact (continuous_const.add (continuous_const.mul continuous_fst)).mul (joint_coord idx)
      · exact continuous_const)
    (fan_inv ne)
  rw [swing_zero ne, swing_one] at first
  rw [fan_one] at second
  exact first.trans second

theorem reflect_sign (valid : Chart func domain) (mem : pt ∈ domain) (idx : Idx) :
    orient.sign (func ∘ reflect idx) (reflect idx pt) = -orient.sign func pt := by
  have base := (orient.deform_swap valid mem (idx := 1) (aux := 2) (by decide)).symm.trans
    (orient.reverse valid pt mem)
  by_cases same : idx = 1
  · exact same.symm ▸ base
  rw [← orient.deform_swap valid mem same, swap_comm idx (1 : Idx),
    orient.deform_swap valid mem (Ne.symm same)]
  exact base

theorem swap_sign (valid : Chart func domain) (ne : idx ≠ aux)
    (mem : relabel (swap idx aux) pt ∈ domain) :
    orient.sign (func ∘ relabel (swap idx aux)) pt = -orient.sign func (relabel (swap idx aux) pt) := by
  have result := (orient.deform_swap valid mem ne).trans (orient.reflect_sign valid mem idx)
  have twice : relabel (swap idx aux) (relabel (swap idx aux) pt) = pt := by
    ext; simp [relabel, move]
  rwa [twice] at result

theorem relabel_sign (perm : Perm Idx) (valid : Chart func domain) (mem : relabel perm pt ∈ domain) :
    orient.sign (func ∘ relabel perm) pt = orient.sign func (relabel perm pt) * Perm.sign perm := by
  induction perm using Perm.swap_induction_on generalizing func domain with
  | one => rw [map_one, mul_one]; rfl
  | swap_mul perm first second ne ih =>
    have eq : ⇑(relabel (swap first second * perm)) = relabel (swap first second) ∘ relabel perm := by
      rfl
    rw [eq, Function.comp_apply] at mem
    rw [eq, ← Function.comp_assoc, Function.comp_apply, ih (valid.reparam _) mem,
      orient.swap_sign valid ne mem, map_mul, Perm.sign_swap ne, neg_one_mul, neg_mul, mul_neg]

theorem across_sign (valid : Chart func domain) (idx : Idx) (perm : Perm Idx)
    (mem : across idx perm pt ∈ domain) :
    orient.sign (func ∘ across idx perm) pt = -(orient.sign func (across idx perm pt) * Perm.sign perm) := by
  have flip := orient.reflect_sign (valid.reparam (relabel perm)) mem idx
  change orient.sign ((func ∘ relabel perm) ∘ reflect idx) (reflect idx (reflect idx pt)) =
    -orient.sign (func ∘ relabel perm) (reflect idx pt) at flip
  rw [reflect_inv idx pt, orient.relabel_sign (pt := reflect idx pt) perm valid mem] at flip
  exact flip

end Orientation
end CFMP7.TopOrient
