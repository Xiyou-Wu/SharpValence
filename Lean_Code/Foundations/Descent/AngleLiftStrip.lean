import Lean_Code.Foundations.Descent.FluxStepMap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

namespace CFMP7.Descent.LogDisk.AngleLift
open Real Set
noncomputable section

def band (L : ℝ) : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L}

theorem site_mem_iff {L x y : ℝ} : site x y ∈ band L ↔ x ∈ Icc 0 L := by
  simp only [band,mem_setOf_eq,site_norm,one_le_exp_iff,exp_le_exp,mem_Icc]

theorem site_exp (x y : ℝ) : site x y = Complex.exp ⟨x,y⟩ :=
  Complex.ext (Complex.exp_re ⟨x,y⟩).symm (Complex.exp_im ⟨x,y⟩).symm

theorem continuous_site {X : Type*} [TopologicalSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun pt => site (u pt) (v pt)) := by
  simp_rw [site_exp,Complex.mk_eq_add_mul_I]
  fun_prop

theorem site_fiber {x y z : ℝ} (he : site x y = site x z) :
    ∃ num : ℤ, y = z + num * (2*π) := by
  rw [site_exp,site_exp,Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨num,hn⟩ := he
  exact ⟨num,by simpa [Complex.mul_im,Complex.mul_re] using congrArg Complex.im hn⟩

private theorem turn_gap {y z : ℝ} (hlt : z < y) (he : site 0 y = site 0 z) :
    z + 2*π ≤ y := by
  obtain ⟨num,rfl⟩ := site_fiber he
  have hp : (0 : ℝ) < num := pos_of_mul_pos_left (by linarith : 0 < (num : ℝ) * (2*π))
    two_pi_pos.le
  have hn : 1 ≤ num := Int.add_one_le_of_lt (by exact_mod_cast hp : (0 : ℤ) < num)
  exact add_le_add_right (le_mul_of_one_le_left two_pi_pos.le (by exact_mod_cast hn)) _

theorem inner_turn {angle : ℝ → ℝ} (ha : Continuous angle)
    (fiber : ∀ y z, site 0 (angle y) = site 0 (angle z) ↔ site 0 y = site 0 z) :
    angle (2*π) - angle 0 = 2*π ∨ angle (2*π) - angle 0 = -(2*π) := by
  have loop := (fiber (2*π) 0).mpr (by simpa using site_period 0 0)
  have avoid (y : ℝ) (hy : y ∈ Ioo 0 (2*π)) (he : site 0 (angle y) = site 0 (angle 0)) :
      False := by
    have gap := turn_gap hy.1 ((fiber y 0).mp he)
    linarith [hy.2]
  rcases lt_trichotomy (angle 0) (angle (2*π)) with hpos | hzero | hneg
  · left
    have lo := turn_gap hpos loop
    by_contra hne
    obtain ⟨y,hy,he⟩ := intermediate_value_Ioo two_pi_pos.le ha.continuousOn
      (show angle 0 + 2*π ∈ Ioo (angle 0) (angle (2*π)) from
        ⟨by linarith [pi_pos],lo.lt_of_ne fun eq => hne (by linarith)⟩)
    exact avoid y hy (by rw [he,site_period])
  · let diff := fun y => angle (y+π) - angle y
    have hd : Continuous diff := (ha.comp (continuous_id.add continuous_const)).sub ha
    have flip : diff π = -diff 0 := by
      dsimp [diff]
      rw [← two_mul,zero_add,hzero]
      ring
    have mem : (0 : ℝ) ∈ uIcc (diff 0) (diff π) := by
      rw [flip,mem_uIcc]
      rcases le_total (diff 0) 0 with hle | hle
      · exact Or.inl ⟨hle,neg_nonneg.mpr hle⟩
      exact Or.inr ⟨neg_nonpos.mpr hle,hle⟩
    obtain ⟨y,_,he⟩ := intermediate_value_uIcc hd.continuousOn mem
    have same : angle (y+π) = angle y := sub_eq_zero.mp he
    have gap := turn_gap (show y < y+π by linarith [pi_pos])
      ((fiber (y+π) y).mp (by rw [same]))
    linarith [pi_pos]
  · right
    have hi := turn_gap hneg loop.symm
    by_contra hne
    obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' two_pi_pos.le ha.continuousOn
      (show angle 0 - 2*π ∈ Ioo (angle (2*π)) (angle 0) from
        ⟨by by_contra bound; apply hne; linarith,by linarith [pi_pos]⟩)
    exact avoid y hy (by rw [he,(site_period 0).sub_eq])

variable {L : ℝ} {f : ℂ → ℂ}

theorem strip_lift (hL : 0 ≤ L) (hf : ContinuousOn f (band L))
    (hn : ∀ z ∈ band L, f z ≠ 0) :
    ∃ angle : ℝ × ℝ → ℝ, Continuous angle ∧
      (∀ x y, angle (x,y+2*π) - angle (x,y) = angle (0,2*π) - angle (0,0)) ∧
      ∀ x y, x ∈ Icc 0 L → site (log ‖f (site x y)‖) (angle (x,y)) = f (site x y) := by
  let clamp := fun pt : ℝ × ℝ => site (min (max 0 pt.1) L) pt.2
  have hc : Continuous clamp := continuous_site (by fun_prop) continuous_snd
  have hm (pt : ℝ × ℝ) : clamp pt ∈ band L :=
    site_mem_iff.mpr ⟨le_min (le_max_left _ _) hL,min_le_right _ _⟩
  let target : C(ℝ × ℝ,ℂ) := ⟨f ∘ clamp,hf.comp_continuous hc hm⟩
  have hz (pt) : target pt ≠ 0 := hn _ (hm pt)
  obtain ⟨lift,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    target (Complex.exp_log (hz (0,0))) hz
  have he (pt) : Complex.exp (lift pt) = f (clamp pt) := congrFun hl pt
  let diff := fun pt : ℝ × ℝ => lift (pt.1,pt.2+2*π) - lift pt
  have hd : Continuous diff := (lift.continuous.comp
    (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub lift.continuous
  have hone (pt) : Complex.exp (diff pt) = 1 := by
    dsimp only [diff]
    rw [Complex.exp_sub,he,he]
    have eq : clamp (pt.1,pt.2+2*π) = clamp pt := site_period _ _
    rw [eq,div_self (hn _ (hm pt))]
  refine ⟨fun pt => (lift pt).im,Complex.continuous_im.comp lift.continuous,?_,?_⟩
  · intro x y
    have eq := Complex.isCoveringMap_exp.const_of_comp hd
      (fun pt qt => Subtype.ext ((hone pt).trans (hone qt).symm)) (x,y) (0,0)
    simpa only [diff,Complex.sub_im,zero_add] using congrArg Complex.im eq
  intro x y hx
  have eq : Complex.exp (lift (x,y)) = f (site x y) := by
    simpa only [clamp,max_eq_right hx.1,min_eq_left hx.2] using he (x,y)
  rw [← eq,Complex.norm_exp,log_exp,site_exp]

private theorem site_reverse (x y : ℝ) : site x (-y) = orient true (site x y) := by
  apply Complex.ext <;> simp [site,orient,Complex.conjLIE_apply]

theorem oriented_strip (hL : 0 ≤ L) (hf : ContinuousOn f (band L))
    (hn : ∀ z ∈ band L, f z ≠ 0) (inner : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1)
    (inj : InjOn f {z : ℂ | ‖z‖ = 1}) :
    ∃ (rev : Bool) (disp : ℝ × ℝ → ℝ), Continuous disp ∧
      (∀ x, Function.Periodic (fun y => disp (x,y)) (2*π)) ∧
      ∀ x y, x ∈ Icc 0 L →
        site (log ‖f (site x y)‖) (y + disp (x,y)) = orient rev (f (site x y)) := by
  obtain ⟨angle,ha,step,he⟩ := strip_lift hL hf hn
  have unit (y) : ‖site 0 y‖ = 1 := by rw [site_norm,exp_zero]
  have rim (y) : site 0 (angle (0,y)) = f (site 0 y) := by
    simpa only [inner _ (unit y),log_one] using he 0 y ⟨le_rfl,hL⟩
  have turn := inner_turn (angle := fun y => angle (0,y))
    (ha.comp (continuous_const.prodMk continuous_id)) (by
      intro y z
      rw [rim,rim]
      exact ⟨inj (unit y) (unit z),congrArg f⟩)
  rcases turn with forward | backward
  · refine ⟨false,fun pt => angle pt - pt.2,ha.sub continuous_snd,?_,?_⟩
    · intro x y
      dsimp
      linarith only [step x y,forward]
    intro x y hx
    rw [add_sub_cancel]
    exact he x y hx
  refine ⟨true,fun pt => -angle pt - pt.2,ha.neg.sub continuous_snd,?_,?_⟩
  · intro x y
    dsimp
    linarith only [step x y,backward]
  intro x y hx
  rw [add_sub_cancel,site_reverse,he x y hx]

end
end CFMP7.Descent.LogDisk.AngleLift
