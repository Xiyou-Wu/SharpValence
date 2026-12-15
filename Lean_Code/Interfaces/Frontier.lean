import Lean_Code.Interfaces.NoPush
import Lean_Code.Interfaces.Walls

/-! R2 §12. An arbitrary homeomorphism of wall regions preserves their
topological boundaries. A point on a wall can be avoided immediately
by moving the whole region toward a point off the wall. Brouwer obstructs
this operation at any interior point. -/
noncomputable section
namespace CFMPA.Review.Walls
open CFMPA.Brouwer CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Descent.Marking
open scoped unitInterval

def spaceOf (x : H) : C := fun i => x.val i.succ
def timeOf (x : C) := Real.sqrt (1 + (x 0)^2 + (x 1)^2 + (x 2)^2)
theorem timeOf_pos (x : C) : 0 < timeOf x := by unfold timeOf; positivity
theorem timeOf_sq (x : C) : (timeOf x)^2 = 1 + (x 0)^2 + (x 1)^2 + (x 2)^2 :=
  Real.sq_sqrt (by positivity)

def coord : H ≃ₜ C where
  toFun := spaceOf
  invFun x := ⟨![timeOf x,x 0,x 1,x 2],by
    constructor
    · change -(timeOf x * timeOf x) + x 0*x 0 + x 1*x 1 + x 2*x 2 = -1
      linarith [timeOf_sq x]
    exact timeOf_pos x⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    fin_cases j
    · change timeOf (spaceOf x) = x.val 0
      have h := x.property.1
      unfold lorentz at h
      have ht : (timeOf (spaceOf x))^2 = 1 + (x.val 1)^2 + (x.val 2)^2 + (x.val 3)^2 :=
        timeOf_sq _
      nlinarith [timeOf_pos (spaceOf x),x.property.2]
    all_goals rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous timeOf
      unfold timeOf
      fun_prop
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2

def euclidean : H ≃ₜ E := coord.trans {
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)
  continuous_invFun := PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ) }

variable {W U : Type} {n : W → V4} {m : U → V4}

theorem point_off (hn : WallNormals n) (i : W) :
    ∃ x : wallRegion n, lorentz x.val.val (n i) < 0 := by
  by_cases h : ∃ j, j ≠ i
  · obtain ⟨j,hj⟩ := h
    obtain ⟨y,hy⟩ := plane_point (hn.1 j)
    exact ⟨⟨y,hn.boundary.2 j hy⟩,hn.strict hj hy⟩
  push Not at h
  obtain ⟨y,hy⟩ := plane_point (hn.1 i)
  let a := fun _ : Unit => -n i
  have hneg (x z : V4) : lorentz x (-z) = -lorentz x z := by
    unfold lorentz
    simp only [Pi.neg_apply]
    ring
  have ht : lorentz (a ()) (a ()) = 1 := by
    dsimp [a]
    rw [hneg,lorentz_swap,hneg,neg_neg,hn.1]
  have hm : y ∈ plane (a ()) := by
    change lorentz y.val (-n i) = 0
    rw [hneg,show lorentz y.val (n i) = 0 from hy,neg_zero]
  have ex : ∃ z : H, lorentz z.val (n i) < 0 := by
    by_contra! h'
    have hh : wallRegion a = univ := eq_univ_iff_forall.mpr fun x _ =>
      show lorentz x.val (-n i) ≤ 0 by rw [hneg]; exact neg_nonpos.mpr (h' x)
    exact wall_not_int (n := a) (i := ()) ht hm (by rw [hh,interior_univ]; trivial)
  obtain ⟨z,hz⟩ := ex
  exact ⟨⟨z,fun j => by rw [h j]; exact hz.le⟩,hz⟩

theorem interior_maps (hm : WallNormals m) (g : wallRegion n ≃ₜ wallRegion m)
    (x : wallRegion n) (hx : x.val ∈ interior (wallRegion n)) :
    (g x).val ∈ interior (wallRegion m) := by
  apply wall_interior hm.1 (fun i j h => (hm.2 i j h).1)
  intro j
  refine ((g x).property j).lt_of_ne (fun he => ?_)
  obtain ⟨z,hz⟩ := point_off hm j
  let F : I → wallRegion n → wallRegion n := fun t y => g.symm (wallArc t (g y) z)
  have hc : Continuous (Function.uncurry F) := g.symm.continuous.comp
    (continuous_wallArc continuous_fst (g.continuous.comp continuous_snd) continuous_const)
  apply no_outpush euclidean x hx F hc
  · intro y
    have H : wallArc 0 (g y) z = g y := Subtype.ext (arc_zero _ _)
    exact (congrArg g.symm H).trans (g.symm_apply_apply _)
  intro t ht y eq
  have e : wallArc t (g y) z = g x := (g.symm_apply_eq.mp eq)
  have hlt : lorentz (wallArc t (g y) z).val.val (m j) < 0 := by
    change lorentz (CFMP7.Descent.Rigidity.normalize (chord t (g y).val z.val)) _ < 0
    rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale]
    apply mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (chord_norm _ _ _))))
    rw [chord,lorentz_add,lorentz_scale,lorentz_scale]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) ((g y).property j))
      (mul_neg_of_pos_of_neg ht hz)
  rw [e] at hlt
  exact hlt.ne he

theorem frontier_iff (hn : WallNormals n) (hm : WallNormals m)
    (g : wallRegion n ≃ₜ wallRegion m) (x : wallRegion n) :
    x.val ∈ frontier (wallRegion n) ↔ (g x).val ∈ frontier (wallRegion m) := by
  constructor
  · intro h
    exact ⟨subset_closure (g x).property,fun hi => h.2
      (by simpa using interior_maps hn g.symm (g x) hi)⟩
  intro h
  exact ⟨subset_closure x.property,fun hi => h.2 (interior_maps hm g x hi)⟩

theorem permute_all (hn : WallNormals n) (hm : WallNormals m)
    (g : wallRegion n ≃ₜ wallRegion m) :
    ∃ q : W ≃ U, ∀ i (x : wallRegion n), x.val ∈ plane (n i) ↔
      (g x).val ∈ plane (m (q i)) :=
  permute hn hm g (frontier_iff hn hm g)

end CFMPA.Review.Walls
#print axioms CFMPA.Review.Walls.frontier_iff
#print axioms CFMPA.Review.Walls.permute_all
