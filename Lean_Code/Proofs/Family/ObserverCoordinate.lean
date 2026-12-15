import Lean_Code.Proofs.Family.ObserverDisk

/-! R2 §4. The stereographic coordinate on the ideal sphere, its omitted
pole and the images of both polar disks. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.IdealDisk Set
open scoped unitInterval Classical
variable {W : Type} {n : W → V4} {a b c : W} {q : V4} (p : Poles n a b)

theorem screen_sq (hq : lorentz q q = 0) (ht : 0 < q 0) (hd : 0 < q 0 + q 3) :
    ‖p.screen q‖^2 = p.scale^2 * (q 0-q 3) / (q 0+q 3) := by
  rw [p.null_screen hq ht,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Complex.sq_norm,Complex.normSq_apply]
  change _ * (q 1*q 1+q 2*q 2) = _
  field_simp
  unfold lorentz at hq
  linear_combination p.scale^2*hq

theorem pole_disks (hq : lorentz q q = 0) (ht : 0 < q 0) (hd : 0 < q 0 + q 3) :
    (‖p.screen q‖ < 1 ↔ 0 < lorentz q (p.vec a)) ∧
    (exp p.H < ‖p.screen q‖ ↔ 0 < lorentz q (p.vec b)) := by
  obtain ⟨_,h0,h3,a1,a2,b1,b2⟩ := p.poleData
  have ha : (q 0+q 3)-p.scale^2*(q 0-q 3) = 2*p.scale*lorentz q (p.vec a) := by
    rw [lorentz,a1,a2]
    unfold scale
    linear_combination -(q 0+q 3)*p.axes.2.2
  have hb : (q 0-q 3)-p.scale^2*(q 0+q 3) = 2*p.scale*lorentz q (p.vec b) := by
    rw [lorentz,b1,b2,h0,h3]
    unfold scale
    linear_combination -(q 0-q 3)*p.axes.2.2
  have hs : 0 < 2*p.scale := mul_pos two_pos p.scale_pos
  constructor
  · rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,p.screen_sq hq ht hd,div_lt_iff₀ hd,
      one_pow,one_mul,← sub_pos,ha,mul_pos_iff_of_pos_left hs]
  rw [← sq_lt_sq₀ (exp_pos _).le (norm_nonneg _),p.screen_sq hq ht hd,lt_div_iff₀ hd,
    p.height.2.1,sq (p.scale^2),mul_assoc,mul_lt_mul_iff_right₀ (sq_pos_of_pos p.scale_pos),
    ← sub_pos,hb,mul_pos_iff_of_pos_left hs]

abbrev finiteSky := {u : Space // (∑ i, u i ^ 2 = 1) ∧ 0 < 1 + u 2}
def infinity : Space := ![0,0,-1]
def origin : finiteSky := ⟨![0,0,1],by rw [Fin.sum_univ_three]; change (0:ℝ)^2 + 0^2+1^2 = 1 ∧ 0 < 1+(1:ℝ); norm_num⟩

theorem omitted (u : Space) (hu : ∑ i, u i ^ 2 = 1) : 0 < 1 + u 2 ↔ u ≠ infinity := by
  constructor
  · rintro h rfl
    change (0:ℝ) < 1 + (-1) at h
    norm_num at h
  intro hi
  by_contra! h
  apply hi
  rw [Fin.sum_univ_three] at hu
  have he : u 2 = -1 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
  rw [he] at hu
  funext i
  fin_cases i <;> simp [infinity] <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]

theorem pole_infty (hn : WallNormals n) (i : W) :
    infinity ∈ CFMPA.Descent.IdealDisk.disk (p.vec i) ↔ i = b := by
  have H : ∑ j, infinity j^2 = 1 := by rw [Fin.sum_univ_three]; change (0:ℝ)^2+0^2+(-1)^2=1;norm_num
  change (∑ j, infinity j^2 = 1) ∧ 0 < lorentz (light infinity) (p.vec i) ↔ i = b
  rw [and_iff_right H]
  by_cases hb : i = b
  · subst i
    simp [lorentz,light,infinity,p.axes.1,p.axes.2.1]
    have := p.poleData.1
    unfold poleGap at this
    linarith
  have hh : 0 < p.vec i 0+p.vec i 3 := by
    by_cases ha : i = a
    · subst i; exact p.scale_pos
    exact (p.off_sep hn ⟨ha,hb⟩).1
  simp [lorentz,light,infinity,hb]
  linarith

def skyInverse (w : ℂ) : finiteSky :=
  let v := WallStep.stereo (w/p.scale)
  have hv : lorentz v v = 0 := by unfold v;rw [WallStep.stereo_pair,dist_self];ring
  have ht : 0 < v 0 := by change 0 < 1+‖w/p.scale‖^2; positivity
  ⟨direction v,(direction_unit hv (fun e => ht.ne' (congrFun e 0))).1,by
    change 0 < 1+(1-‖w/p.scale‖^2)/(1+‖w/p.scale‖^2)
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
    linarith⟩

theorem screen_light (u : finiteSky) : p.screen (light u.val) =
    (p.scale : ℂ) * WallStep.coord (light u.val) := by
  rw [p.null_screen (light_null u.property.1) one_pos]
  unfold WallStep.coord WallStep.flat rayOf
  rw [div_eq_mul_inv,Complex.ofReal_mul,mul_assoc,Complex.real_smul]

def coordinate : finiteSky ≃ₜ ℂ where
  toFun u := p.screen (light u.val)
  invFun := p.skyInverse
  left_inv u := by
    apply Subtype.ext
    change direction (WallStep.stereo (p.screen (light u.val)/p.scale)) = u.val
    have d : 0 < light u.val 0 + light u.val 3 := u.property.2
    rw [p.screen_light,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.scale_pos.ne'),
      WallStep.stereo_coord (light_null u.property.1) d]
    funext j
    rw [direction,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _
      (div_pos two_pos d).ne']
    fin_cases j <;> exact div_one _
  right_inv w := by
    let v := WallStep.stereo (w/p.scale)
    have hv : lorentz v v = 0 := by unfold v;rw [WallStep.stereo_pair,dist_self];ring
    have ht : 0 < v 0 := by change 0 < 1+‖w/p.scale‖^2; positivity
    exact (p.null_direction hv ht).symm.trans (p.stereo_screen w)
  continuous_toFun := by
    have he (u : finiteSky) : p.screen (light u.val) =
        ((p.scale / (1 + u.val 2) : ℝ) : ℂ) * ((u.val 0 : ℂ) + (u.val 1 : ℂ)*Complex.I) := by
      rw [p.null_screen (light_null u.property.1) one_pos]
      congr 1
      apply Complex.ext <;> simp [rayOf,light]
    simp_rw [he]
    have hc (i : Fin 3) : Continuous (fun u : finiteSky => u.val i) := (continuous_apply i).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (hc 2)) (fun u => u.property.2.ne'))).mul
      ((Complex.continuous_ofReal.comp (hc 0)).add ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [direction,WallStep.stereo] <;>
      exact Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)

theorem coordinate_origin : p.coordinate origin = 0 := by
  change p.screen (light origin.val) = _
  simp [screen,origin,light,rayOf,show (⟨0,0⟩:ℂ)=0 from rfl]

theorem coordinate_disks (hn : WallNormals n) :
    p.coordinate '' {u | u.val ∈ CFMPA.Descent.IdealDisk.disk (p.vec a)} = {w | ‖w‖ < 1} ∧
    p.coordinate '' {u | u.val ∈ CFMPA.Descent.IdealDisk.disk (p.vec b)} = {w | exp p.H < ‖w‖} ∧
    ∀ c, Off a b c → p.coordinate '' {u | u.val ∈ CFMPA.Descent.IdealDisk.disk (p.vec c)} =
      Metric.ball (p.z c) (p.radius c) := by
  have aux (i : W) (V : Set ℂ)
      (h : ∀ u : finiteSky, p.coordinate u ∈ V ↔ 0 < lorentz (light u.val) (p.vec i)) :
      p.coordinate '' {u | u.val ∈ CFMPA.Descent.IdealDisk.disk (p.vec i)} = V := by
    ext w
    obtain ⟨u,rfl⟩ := p.coordinate.surjective w
    rw [p.coordinate.injective.mem_set_image,h]
    exact and_iff_right u.property.1
  refine ⟨aux _ _ (fun u => (p.pole_disks (light_null u.property.1) one_pos u.property.2).1),
    aux _ _ (fun u => (p.pole_disks (light_null u.property.1) one_pos u.property.2).2),
    fun c hc => aux _ _ (fun u => p.view_disk_iff hn hc (light_null u.property.1) one_pos u.property.2)⟩

end CFMPA.Quant.Axis.Poles
