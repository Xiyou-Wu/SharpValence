import Lean_Code.Foundations.Descent.FluxStepArc

namespace CFMP7.Descent.LogDisk
open Real Set Metric MeasureTheory
noncomputable section

def site (x y : ℝ) : ℂ := ⟨exp x * cos y, exp x * sin y⟩
def axial (c : ℂ) (r a : ℝ) := log ‖c‖ - area r + X r a
def phase (c : ℂ) (r a : ℝ) := c.arg + Y r a
def rim (c : ℂ) (r a : ℝ) := site (axial c r a) (phase c r a)

theorem site_cont {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => site (x t) (y t)) := by
  have eq : (fun t => site (x t) (y t)) = fun t => circleMap 0 (exp (x t)) (y t) := by
    funext t
    rw [circleMap_zero,Complex.exp_mul_I]
    apply Complex.ext <;> simp only [site,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_im,Complex.add_im,Complex.I_re,Complex.I_im,
      Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im]
      <;> ring
  rw [eq]
  unfold circleMap
  fun_prop

theorem site_norm (x y : ℝ) : ‖site x y‖ = exp x := by
  have he : ‖site x y‖^2 = exp x ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,site]
    dsimp
    linear_combination exp x ^ 2 * sin_sq_add_cos_sq y
  nlinarith [norm_nonneg (site x y),exp_pos x]

theorem site_period (x : ℝ) : Function.Periodic (site x) (2*π) := by
  intro t
  simp [site]

variable {c : ℂ} {r x y a : ℝ}

theorem site_dist (hc : 0 < ‖c‖) (r x y : ℝ) :
    dist (site x y) c ^ 2 - r^2 = ‖c‖^2 *
      ((exp x / ‖c‖ - cos (y-c.arg))^2 + sin (y-c.arg)^2 - (r/‖c‖)^2) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  change (exp x * cos y - c.re) * _ + (exp x * sin y - c.im) * _ - _ = _
  simp only [site,← Complex.norm_mul_cos_arg c,← Complex.norm_mul_sin_arg c]
  field_simp
  linear_combination exp x ^ 2 * sin_sq_add_cos_sq y + ‖c‖ ^ 2 * sin_sq_add_cos_sq c.arg -
    ‖c‖ ^ 2 * sin_sq_add_cos_sq (y-c.arg) + 2 * exp x * ‖c‖ * cos_sub y c.arg

theorem Good.expr (hr : Good r) (hc : 0 < ‖c‖) (a : ℝ) :
    exp (axial c r a) / ‖c‖ = D r a + r * cos a := by
  rw [axial,X,show log ‖c‖ - area r + (log (D r a + r*cos a) + area r) =
    log ‖c‖ + log (D r a + r*cos a) by ring,exp_add,exp_log hc,exp_log (hr.offset a)]
  exact mul_div_cancel_left₀ _ hc.ne'

theorem Good.sinY (hr : Good r) (a : ℝ) : sin (Y r a) = r * sin a :=
  sin_arcsin (hr.bound a).1.le (hr.bound a).2.le

theorem cosY (r a : ℝ) : cos (Y r a) = D r a := cos_arcsin _

theorem rim_sphere (hr : 0 < r) (ho : r < ‖c‖) (a : ℝ) :
    rim c (r/‖c‖) a ∈ sphere c r := by
  have hc := hr.trans ho
  have hg : Good (r/‖c‖) := ⟨div_pos hr hc,(div_lt_one hc).mpr ho⟩
  rw [mem_sphere,rim]
  apply (sq_eq_sq₀ dist_nonneg hr.le).mp
  rw [← sub_eq_zero,site_dist hc,hg.expr hc,phase,add_sub_cancel_left,cosY,hg.sinY]
  linear_combination ‖c‖ ^ 2 * (r/‖c‖)^2 * sin_sq_add_cos_sq a

theorem Good.rim_cont (hr : Good r) (c : ℂ) : Continuous (rim c r) :=
  site_cont (continuous_const.add hr.contX) (continuous_const.add hr.contY)

theorem rim_period (c : ℂ) (r : ℝ) : Function.Periodic (rim c r) (2*π) := by
  intro t
  simp [rim,axial,phase,X,Y,D]

theorem narrow_cos {t : ℝ} (ht : |t| ≤ π) (hp : 0 < cos t) : |t| < π/2 := by
  by_contra! hn
  have he := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) ht hn
  rw [cos_abs,cos_pi_div_two] at he
  exact hp.not_ge he

theorem site_cos_pos (hr : 0 < r) (ho : r < ‖c‖) (h : dist (site x y) c ≤ r) :
    0 < cos (y-c.arg) := by
  have hc := hr.trans ho
  have he := sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg h 2)
  rw [site_dist hc] at he
  have hh := nonpos_of_mul_nonpos_right he (sq_pos_of_pos hc)
  have hs := sin_sq_add_cos_sq (y-c.arg)
  have hs' : (r/‖c‖)^2 < 1 := by
    have ht := (div_lt_one hc).mpr ho
    nlinarith [div_pos hr hc]
  by_contra! hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (div_pos (exp_pos x) hc).le hn,
    sq_nonneg (exp x / ‖c‖)]

private theorem narrow_lift {f : ℝ → ℝ} (hf : Continuous f) (hc : ∀ t, 0 < cos (f t)) :
    ∃ k : ℤ, ∀ t, |f t - k • (2*π)| < π/2 := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (f 0) (-π)
  let g (t : ℝ) := f t - k • (2*π)
  have hg : Continuous g := hf.sub continuous_const
  have hp (t) : 0 < cos (g t) := by simp [g,zsmul_eq_mul,cos_sub_int_mul_two_pi,hc t]
  have h0 : |g 0| < π/2 := narrow_cos (abs_le.mpr ⟨hk.1,by unfold g; linarith [hk.2]⟩) (hp 0)
  refine ⟨k,fun t => ?_⟩
  by_contra! hn
  obtain ⟨z,hz⟩ := intermediate_value_univ 0 t hg.abs (show π/2 ∈ Icc |g 0| |g t| from ⟨h0.le,hn⟩)
  have hh := hp z
  dsimp only at hz
  rw [← cos_abs,hz,cos_pi_div_two] at hh
  exact lt_irrefl _ hh

private theorem sphere_lift {f g : ℝ → ℝ} (hr : 0 < r) (ho : r < ‖c‖)
    (hg : Continuous g) (hs : ∀ t, site (f t) (g t) ∈ sphere c r) :
    ∃ y, ∀ t, ∃ b, f t = axial c (r/‖c‖) b ∧ g t = y + Y (r/‖c‖) b := by
  have hc := hr.trans ho
  have hgood : Good (r/‖c‖) := ⟨div_pos hr hc,(div_lt_one hc).mpr ho⟩
  obtain ⟨k,hk⟩ := narrow_lift (hg.sub (continuous_const (y := c.arg)))
    (fun t => site_cos_pos hr ho (mem_sphere.mp (hs t)).le)
  refine ⟨c.arg + k • (2*π),fun t => ?_⟩
  let w := g t - c.arg - k • (2*π)
  have hw : |w| < π/2 := hk t
  have sw : sin w = sin (g t-c.arg) := by simp [w,zsmul_eq_mul,sin_sub_int_mul_two_pi]
  have cw : cos w = cos (g t-c.arg) := by simp [w,zsmul_eq_mul,cos_sub_int_mul_two_pi]
  let z : ℂ := ⟨exp (f t)/‖c‖ - cos w,sin w⟩
  have hz : ‖z‖ = r/‖c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hgood.1.le).mp
    have eq := site_dist hc r (f t) (g t)
    rw [mem_sphere.mp (hs t),sub_self,← sw,← cw] at eq
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only [z]
    simpa only [pow_two,sub_eq_zero] using
      (mul_eq_zero.mp eq.symm).resolve_left (sq_pos_of_pos hc).ne'
  have si : r/‖c‖ * sin z.arg = sin w := hz ▸ Complex.norm_mul_sin_arg z
  have co : r/‖c‖ * cos z.arg = exp (f t)/‖c‖ - cos w := hz ▸ Complex.norm_mul_cos_arg z
  have hy : Y (r/‖c‖) z.arg = w := by
    rw [Y,si,arcsin_sin (abs_lt.mp hw).1.le (abs_lt.mp hw).2.le]
  refine ⟨z.arg,?_,?_⟩
  · apply exp_injective
    apply (div_left_inj' hc.ne').mp
    rw [hgood.expr hc,← cosY,hy,co]
    ring
  rw [hy]
  unfold w
  ring

variable {I : Type} {L M : ℝ} {c d : I → ℂ} {r s : I → ℝ}

def residual (L : ℝ) (c : I → ℂ) (r : I → ℝ) :=
  {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L ∧ ∀ i, r i ≤ dist z (c i)}

theorem Carpet.sphere_mem (hc : Carpet L c r) {i : I} {z : ℂ} (hm : z ∈ sphere (c i) (r i)) :
    z ∈ residual L c r := by
  have hcl : z ∈ closure (ball (c i) (r i)) := by
    rw [closure_ball _ (hc.radii i).ne']
    exact sphere_subset_closedBall hm
  have closed : IsClosed {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hg := closure_minimal ((hc.inside i).trans (show Annulus.openBand L ⊆
    {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ exp L} from fun _ h => ⟨h.1.le,h.2.le⟩)) closed hcl
  refine ⟨hg.1,hg.2,fun j => le_of_not_gt ?_⟩
  by_cases ne : i = j
  · subst j
    exact fun hh => (mem_sphere.mp hm).not_lt (mem_ball.mp hh)
  exact Set.disjoint_left.mp ((hc.apart ne).closure_left isOpen_ball) hcl

theorem Carpet.rim_mem (hc : Carpet L c r) (i : I) (a : ℝ) :
    rim (c i) (ratio c r i) a ∈ residual L c r :=
  hc.sphere_mem (rim_sphere (hc.radii i) (hc.off i) a)

theorem Carpet.axial_mem (hc : Carpet L c r) (i : I) (a : ℝ) :
    axial (c i) (ratio c r i) a ∈ Icc 0 L := by
  obtain ⟨hl,hr,_⟩ := hc.rim_mem i a
  rw [rim,site_norm,← exp_zero] at hl
  rw [rim,site_norm] at hr
  exact ⟨exp_le_exp.mp hl,exp_le_exp.mp hr⟩

def shift (u v : ℂ → ℝ) (x y : ℝ) := site (x + u (site x y)) (y + v (site x y))

theorem Carpet.boundary_image (hc : Carpet L c r) (hd : Carpet M d s) {u v : ℂ → ℝ}
    {centers : I → ℂ} (hn : ∀ i, ‖centers i‖ = ‖d i‖)
    (hu : ContinuousOn u (residual L c r)) (hv : ContinuousOn v (residual L c r))
    (map : ∀ i x y, site x y ∈ sphere (c i) (r i) → shift u v x y ∈ sphere (centers i) (s i))
    (i : I) : Image (ratio c r i) (ratio d s i) (u ∘ rim (c i) (ratio c r i))
      (v ∘ rim (c i) (ratio c r i)) := by
  have cu := hu.comp_continuous ((hc.good i).rim_cont (c i)) (hc.rim_mem i)
  have cv := hv.comp_continuous ((hc.good i).rim_cont (c i)) (hc.rim_mem i)
  refine ⟨hc.good i,hd.good i,cu,cv,?_⟩
  have cy : Continuous (phase (c i) (ratio c r i)) := continuous_const.add (hc.good i).contY
  obtain ⟨y,hy⟩ := sphere_lift (f := fun t => axial (c i) (ratio c r i) t +
      u (rim (c i) (ratio c r i) t)) (hd.radii i)
    (show s i < ‖centers i‖ by rw [hn]; exact hd.off i) (cy.add cv)
    (fun t => map i _ _ (rim_sphere (hc.radii i) (hc.off i) t))
  refine ⟨log ‖d i‖ - area (ratio d s i) - (log ‖c i‖ - area (ratio c r i)),y-(c i).arg,fun t => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hy t
  refine ⟨b,?_,?_⟩ <;> simp only [Pi.add_apply,Function.comp_apply,phase,axial,ratio,hn] at hb hb' ⊢ <;>
    linarith

def transverse (c : ℂ) (r a : ℝ) := -axial c r (a+π/2)

theorem Good.sweepH {r : ℝ} (hr : Good r) (c : ℂ) :
    Sweep (phase c r) (fun x => R r x * cos x) := by
  refine ⟨fun x => (hr.dY x).const_add _,hr.contR.mul continuous_cos,
    fun a ha => mul_pos (hr.curvature _) (cos_pos_of_mem_Ioo ha),?_,?_⟩
  · intro a; simp [R,D,sin_pi_sub,cos_pi_sub]
  intro a; simp [R,D]

theorem Good.sweepV {r : ℝ} (hr : Good r) (c : ℂ) :
    Sweep (transverse c r) (fun x => R r (x+π/2) * sin (x+π/2)) := by
  refine ⟨?_,(hr.contR.mul continuous_sin).comp (continuous_id.add continuous_const),?_,?_,?_⟩
  · intro x
    have hd := ((hr.dX (x+π/2)).const_add (log ‖c‖ - area r)).neg.comp x
      ((hasDerivAt_id' x).add_const (π/2))
    simpa only [neg_mul,neg_neg,mul_one] using hd
  · intro a ha
    rw [sin_add_pi_div_two]
    exact mul_pos (hr.curvature _) (cos_pos_of_mem_Ioo ha)
  · intro a
    simp [R,D,sin_add_pi_div_two,cos_pi_sub]
  intro a; simp [R,D,sin_add_pi_div_two]

theorem Carpet.transverse_mem (hc : Carpet L c r) (i : I) (a : ℝ) :
    transverse (c i) (ratio c r i) a ∈ Icc (-L) 0 :=
  ⟨neg_le_neg (hc.axial_mem i _).2,neg_nonpos.mpr (hc.axial_mem i _).1⟩

theorem phase_mem (c : ℂ) (r a : ℝ) : phase c r a ∈ Icc (c.arg-π) (c.arg-π+2*π) := by
  unfold phase Y
  constructor
  · linarith [neg_pi_div_two_le_arcsin (r*sin a),pi_pos]
  linarith [arcsin_le_pi_div_two (r*sin a),pi_pos]

end
end CFMP7.Descent.LogDisk
