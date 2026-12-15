import Lean_Code.Proofs.Family.ObserverLayer
import Lean_Code.Proofs.Descent.IdealDisk
import Lean_Code.Interfaces.Annular
import Lean_Code.Foundations.Descent.WallStepChart

/-! R2 §§3–4. In the actual aligned coordinates, the ideal punctures
are the Euclidean round disks used in the turn computation. Their point
sets are the complete radial images from every interior observer. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.IdealDisk CFMPA.Quant.Axis.Poles Set
open scoped Classical
variable {W : Type} {n : W → V4} {a b c : W} {q : V4} (p : Poles n a b)

private theorem null_identity (u v : V4) (a b k : ℝ)
    (hu : lorentz u u = 0) (hv : lorentz v v = 1)
    (ha : a * (u 0 + u 3) = k) (hb : b * (v 0 + v 3) = k) :
    ‖(a : ℂ) * rayOf u - (b : ℂ) * rayOf v‖ ^ 2 - b^2 =
      2*a*b*(-lorentz u v) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [rayOf, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  unfold lorentz at *
  linear_combination a^2 * hu + b^2 * hv +
    (a * (u 0 - u 3) - b * (v 0 - v 3)) * (ha - hb)

theorem Poles.null_screen (hq : lorentz q q = 0) (ht : 0 < q 0) :
    p.screen q = ((p.scale / (q 0 + q 3) : ℝ) : ℂ) * rayOf q := by
  have he : q 1^2 + q 2^2 + q 3^2 = q 0 ^ 2 := by unfold lorentz at hq; linarith
  rw [screen,he,sqrt_sq ht.le]

theorem Poles.view_disk_iff (hn : WallNormals n) (hc : Off a b c)
    (hq : lorentz q q = 0) (ht : 0 < q 0) (hd : 0 < q 0 + q 3) :
    p.screen q ∈ Metric.ball (p.z c) (p.radius c) ↔ 0 < lorentz q (p.vec c) := by
  let k := p.scale / (q 0 + q 3)
  have hk : 0 < k := div_pos p.scale_pos hd
  have hp := p.radius_pos hn c
  have hs : p.radius c * (p.vec c 0 + p.vec c 3) = p.scale := by
    rw [radius,if_pos hc,div_mul_cancel₀ _ (p.off_sep hn hc).1.ne']
  have he : ‖p.screen q - p.z c‖^2 - p.radius c ^ 2 =
      2*k*p.radius c*(-lorentz q (p.vec c)) := by
    rw [p.null_screen hq ht]
    exact null_identity _ _ _ _ _ hq ((p.iso _ _).trans (hn.1 _))
      (div_mul_cancel₀ _ hd.ne') hs
  rw [Metric.mem_ball,dist_eq_norm]
  constructor
  · intro h
    have e : 2*k*p.radius c*(-lorentz q (p.vec c)) < 0 := by
      rw [← he]; nlinarith [norm_nonneg (p.screen q - p.z c)]
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right e (by positivity))
  · intro h
    have e := mul_neg_of_pos_of_neg (show 0 < 2*k*p.radius c by positivity) (neg_neg_of_pos h)
    rw [← he] at e
    nlinarith

theorem Poles.wall_disk (hn : WallNormals n) (hc : Off a b c)
    {o x : CFMP7.Descent.Rigidity.H} (ho : p.Inside o) (hx : x ∈ plane (p.vec c)) :
    p.view o x ∈ Metric.ball (p.z c) (p.radius c) := by
  have ht := end_future (show x ≠ o by intro e; subst x; exact (ho _).ne hx)
  have hq : rayOf (endVec o x) ≠ 0 := by
    intro he
    have h := p.wall_re hn hc ho hx
    simp [view,screen,he] at h
  have hd : 0 < endVec o x 0 + endVec o x 3 := by
    have h := p.screen_pos hq
    have e : (endVec o x 1)^2 + (endVec o x 2)^2 + (endVec o x 3)^2 = (endVec o x 0)^2 := by
      have hh := end_null o x
      unfold lorentz at hh; linarith
    rw [e,sqrt_sq ht.le] at h
    exact lt_of_not_ge fun e => h.not_ge (div_nonpos_of_nonneg_of_nonpos p.scale_pos.le e)
  apply (p.view_disk_iff hn hc (end_null o x) ht hd).mpr
  change lorentz x.val (p.vec c) = 0 at hx
  rw [endVec,lorentz_add,lorentz_scale,hx,zero_add]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (rayCoeff_pos _ _)) (ho _)

theorem Poles.stereo_screen (w : ℂ) :
    p.screen (WallStep.stereo (w / p.scale)) = w := by
  let u := w / p.scale
  have h : lorentz (WallStep.stereo u) (WallStep.stereo u) = 0 := by
    rw [WallStep.stereo_pair,dist_self]; ring
  have he : 0 < WallStep.stereo u 0 := by change 0 < 1 + ‖u‖^2; positivity
  rw [p.null_screen h he]
  change ((p.scale / (1 + ‖u‖^2 + (1 - ‖u‖^2)) : ℝ) : ℂ) * (⟨2*u.re,2*u.im⟩ : ℂ) = _
  rw [show (⟨2*u.re,2*u.im⟩ : ℂ) = 2*u by apply Complex.ext <;> simp]
  rw [show 1 + ‖u‖^2 + (1 - ‖u‖^2) = 2 by ring]
  unfold u
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.scale_pos.ne']

theorem Poles.null_direction (hq : lorentz q q = 0) (ht : 0 < q 0) :
    p.screen q = p.screen (light (direction q)) := by
  obtain ⟨hu,he⟩ := direction_unit hq (fun e => ht.ne' (congrFun e 0))
  rw [p.null_screen hq ht,p.null_screen (light_null hu) (by exact one_pos)]
  let v := light (direction q)
  have hr : rayOf q = (q 0 : ℂ) * rayOf v := by
    conv_lhs => arg 1; rw [he]
    apply Complex.ext <;> simp [v,rayOf]
  have hd : q 0 + q 3 = q 0 * (v 0 + v 3) := by
    rw [mul_add,show v 0 = 1 from rfl,mul_one]
    exact congrArg (q 0 + ·) (congrFun he 3)
  rw [hr,hd,← mul_assoc,← Complex.ofReal_mul,mul_comm (q 0) (v 0 + v 3),← div_div,
    div_mul_cancel₀ _ ht.ne']

theorem Poles.wall_disk_image (hn : WallNormals n) (hc : Off a b c)
    {o : CFMP7.Descent.Rigidity.H} (ho : p.Inside o) :
    p.view o '' plane (p.vec c) = Metric.ball (p.z c) (p.radius c) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro w ⟨x,hx,rfl⟩
    exact p.wall_disk hn hc ho hx
  intro w hw
  let q := WallStep.stereo (w/p.scale)
  have hq : lorentz q q = 0 := by unfold q; rw [WallStep.stereo_pair,dist_self]; ring
  have ht : 0 < q 0 := by change 0 < 1 + ‖w/p.scale‖^2; positivity
  have hd : 0 < q 0 + q 3 := by
    change 0 < (1+‖w/p.scale‖^2)+(1-‖w/p.scale‖^2)
    linarith
  have he : p.screen q = w := p.stereo_screen w
  have hp := (p.view_disk_iff hn hc hq ht hd).mp (he.symm ▸ hw)
  obtain ⟨hu,eq⟩ := direction_unit hq (fun e => ht.ne' (congrFun e 0))
  rw [eq,lorentz_scale] at hp
  let u : ↥(CFMPA.Descent.IdealDisk.disk (p.vec c)) := ⟨direction q,hu,pos_of_mul_pos_right hp ht.le⟩
  let x := crossing (ho c) u
  have hx : x.val ≠ o := by
    intro e
    have H := x.property
    rw [e] at H
    exact (ho _).ne H
  refine ⟨x.val,x.property,?_⟩
  unfold view x
  rw [p.null_direction (end_null _ _) (end_future hx),from_crossing]
  exact (p.null_direction hq ht).symm.trans he

end CFMPA.Quant.Axis
#print axioms CFMPA.Quant.Axis.Poles.wall_disk_image
