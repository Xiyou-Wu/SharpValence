import Lean_Code.Foundations.Descent.FluxStepSum

namespace CFMP7.Descent.LogDisk
open Real Set Metric MeasureTheory
noncomputable section

variable {I : Type} {L : ℝ} {c : I → ℂ} {r : I → ℝ}

def SectionData (a b : ℝ) (P : ℝ → ℂ) (c : ℂ) (r : ℝ) (u : ℂ → ℝ) (w : ℝ) : Prop :=
  ∃ l z, a ≤ l ∧ l ≤ z ∧ z ≤ b ∧ (∀ t ∈ Icc a b, P t ∈ ball c r ↔ t ∈ Ioo l z) ∧
    u (P z) - u (P l) = w

theorem Carpet.trace (hc : Carpet L c r) {a b delta : ℝ} {S : Set ℝ} {P : ℝ → ℂ}
    {u : ℂ → ℝ} {w : I → ℝ} (hab : a ≤ b) (hP : Continuous P)
    (hside : ∀ t ∈ Icc a b, 1 ≤ ‖P t‖ ∧ ‖P t‖ ≤ exp L)
    (hu : ContinuousOn u (residual L c r)) (eq : u (P b) - u (P a) = delta)
    (im : ∀ t, P t ∈ residual L c r → u (P t) ∈ S)
    (cut : ∀ i, SectionData a b P (c i) (r i) u (w i)) : LineTrace w delta S := by
  unfold SectionData at cut
  choose l z hl hz hb he hw using cut
  let E := Icc a b \ ⋃ i, Ioo (l i) (z i)
  have avoid (i) : Disjoint E (Ioo (l i) (z i)) :=
    disjoint_left.mpr fun _ ht hm => ht.2 (mem_iUnion.mpr ⟨i,hm⟩)
  have dis (i j) (ne : i ≠ j) : Disjoint (Ioo (l i) (z i)) (Ioo (l j) (z j)) := by
    refine disjoint_left.mpr fun t hi hj => ?_
    have ht : t ∈ Icc a b := ⟨(hl i).trans hi.1.le,hi.2.le.trans (hb i)⟩
    exact disjoint_left.mp (hc.apart ne) ((he i t ht).mpr hi) ((he j t ht).mpr hj)
  have ends (i) (hi : l i < z i) : l i ∈ E ∧ z i ∈ E := by
    have edge (t) (ht : t ∈ Icc (l i) (z i)) (hend : t ∉ Ioo (l i) (z i)) : t ∈ E := by
      refine ⟨⟨(hl i).trans ht.1,ht.2.trans (hb i)⟩,fun hin => ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hin
      by_cases ne : i = j
      · subst j; exact hend hj
      rw [← closure_Ioo hi.ne] at ht
      exact disjoint_left.mp ((dis i j ne).closure_left isOpen_Ioo) ht hj
    exact ⟨edge _ (left_mem_Icc.mpr hi.le) (fun h => lt_irrefl _ h.1),
      edge _ (right_mem_Icc.mpr hi.le) (fun h => lt_irrefl _ h.2)⟩
  have gaps : Gaps E l z := by
    refine ⟨isCompact_Icc.diff (isOpen_iUnion (fun i => isOpen_Ioo)),hz,ends,avoid,?_,?_⟩
    · intro i j hi el ez
      by_contra ne
      obtain ⟨t,ht,ht'⟩ := exists_between hi
      exact disjoint_left.mp (dis i j ne) ⟨ht,ht'⟩ ⟨el ▸ ht,ez ▸ ht'⟩
    intro x hx y hy lt hem
    obtain ⟨t,hx',hy'⟩ := exists_between lt
    have mem : t ∈ ⋃ i, Ioo (l i) (z i) := by
      by_contra hn
      exact disjoint_left.mp hem ⟨⟨hx.1.1.trans hx'.le,hy'.le.trans hy.1.2⟩,hn⟩ ⟨hx',hy'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    obtain ⟨hs,ht⟩ := ends i (hi.1.trans hi.2)
    refine ⟨i,le_antisymm (le_of_not_gt fun h => disjoint_left.mp hem hs ⟨h,hi.1.trans hy'⟩)
      (le_of_not_gt fun h => disjoint_left.mp (avoid i) hx ⟨h,hx'.trans hi.2⟩),
      le_antisymm (le_of_not_gt fun h => disjoint_left.mp (avoid i) hy ⟨hi.1.trans hy',h⟩)
      (le_of_not_gt fun h => disjoint_left.mp hem ht ⟨hx'.trans hi.2,h⟩)⟩
  have hm : MapsTo P E (residual L c r) := fun t ht =>
    ⟨(hside t ht.1).1,(hside t ht.1).2,fun i => le_of_not_gt fun hh =>
      ht.2 (mem_iUnion.mpr ⟨i,(he i t ht.1).mp hh⟩)⟩
  refine ⟨E,l,z,u ∘ P,a,b,gaps,⟨left_mem_Icc.mpr hab,?_⟩,⟨right_mem_Icc.mpr hab,?_⟩,
    hab,diff_subset,hu.comp hP.continuousOn hm,?_,eq,hw⟩
  · intro hin; obtain ⟨i,hi⟩ := mem_iUnion.mp hin; exact hi.1.not_ge (hl i)
  · intro hin; obtain ⟨i,hi⟩ := mem_iUnion.mp hin; exact hi.2.not_ge (hb i)
  rintro _ ⟨t,ht,rfl⟩
  exact im _ (hm ht)

theorem site_mod (x a y : ℝ) : site x (toIocMod two_pi_pos a y) = site x y :=
  (site_period x).sub_zsmul_eq _

variable {z : ℂ} {rad x y a : ℝ}

theorem horiz_range (hr : 0 < rad) (ho : rad < ‖z‖) (hm : site x y ∈ ball z rad) :
    toIocMod two_pi_pos (z.arg-π) y ∈ phase z (rad/‖z‖) '' halfArc := by
  have hc := hr.trans ho
  have hg : Good (rad/‖z‖) := ⟨div_pos hr hc,(div_lt_one hc).mpr ho⟩
  let t := toIocMod two_pi_pos (z.arg-π) y
  have ht : t ∈ Ioc (z.arg-π) (z.arg-π+2*π) := toIocMod_mem_Ioc _ _ _
  have hd : dist (site x t) z < rad := by rw [show site x t = _ from site_mod _ _ y]; exact hm
  have hp := narrow_cos (show |t-z.arg| ≤ π by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])
    (site_cos_pos hr ho hd.le)
  have he := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg hr.le).mpr hd)
  rw [site_dist hc] at he
  have hs : |sin (t-z.arg)| < rad/‖z‖ := by
    rw [← abs_of_pos hg.1,← sq_lt_sq]
    nlinarith [neg_of_mul_neg_right he (sq_nonneg _),sq_nonneg (exp x/‖z‖-cos (t-z.arg))]
  rw [(hg.sweepH z).range]
  change t ∈ _
  simp only [phase,Y,sin_neg,sin_pi_div_two,mul_neg,mul_one]
  have hh := arcsin_sin (abs_lt.mp hp).1.le (abs_lt.mp hp).2.le
  exact ⟨by linarith [arcsin_le_arcsin (abs_lt.mp hs).1.le],
    by linarith [arcsin_le_arcsin (abs_lt.mp hs).2.le]⟩

theorem horiz_ball (hr : 0 < rad) (ho : rad < ‖z‖) (ha : a ∈ halfArc) (x : ℝ) :
    site x (phase z (rad/‖z‖) a) ∈ ball z rad ↔
      x ∈ Ioo (axial z (rad/‖z‖) (π-a)) (axial z (rad/‖z‖) a) := by
  have hc := hr.trans ho
  have hg : Good (rad/‖z‖) := ⟨div_pos hr hc,(div_lt_one hc).mpr ho⟩
  have ht := mul_nonneg hg.1.le (cos_nonneg_of_mem_Icc ha)
  have eq : D (rad/‖z‖) (π-a) = D (rad/‖z‖) a := by rw [D,D,sin_pi_sub]
  have mulneg (u : ℝ) : ‖z‖^2*u < 0 ↔ u < 0 := by
    exact ⟨fun h => neg_of_mul_neg_right h (sq_nonneg _),mul_neg_of_pos_of_neg (sq_pos_of_pos hc)⟩
  have less (u v : ℝ) : u < v ↔ exp u/‖z‖ < exp v/‖z‖ := by
    rw [div_lt_div_iff_of_pos_right hc,exp_lt_exp]
  rw [mem_ball,← sq_lt_sq₀ dist_nonneg hr.le,← sub_neg,site_dist hc,
    mulneg,phase,add_sub_cancel_left,cosY,hg.sinY,mem_Ioo,less _ x,less x _,
    hg.expr hc,hg.expr hc,eq,cos_pi_sub]
  have hh := congrArg (fun t => (rad/‖z‖)^2*t) (sin_sq_add_cos_sq a)
  rw [show (exp x / ‖z‖ - D (rad / ‖z‖) a)^2 + (rad / ‖z‖ * sin a)^2 - (rad/‖z‖)^2 < 0 ↔
    (exp x / ‖z‖ - D (rad / ‖z‖) a)^2 < (rad/‖z‖*cos a)^2 by constructor <;> intro h <;>
      linarith only [h,hh],sq_lt_sq,abs_of_nonneg ht,abs_lt]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem Carpet.sectionH (hc : Carpet L c r) (u : ℂ → ℝ) (t : ℝ) (i : I) :
    SectionData 0 L (fun x => site x t) (c i) (r i) u (jumpH (c i) (ratio c r i) u t) := by
  let q := ratio c r i
  let y := toIocMod two_pi_pos ((c i).arg-π) t
  have eq (x : ℝ) : site x y = site x t := site_mod _ _ _
  by_cases hy : y ∈ phase (c i) q '' halfArc
  · obtain ⟨a,ha,he⟩ := hy
    have ball (x) : site x t ∈ ball (c i) (r i) ↔
        x ∈ Ioo (axial (c i) q (π-a)) (axial (c i) q a) := by
      rw [← eq x,← he]
      exact horiz_ball (hc.radii i) (hc.off i) ha x
    have ord : axial (c i) q (π-a) ≤ axial (c i) q a := by
      have hh := mul_nonneg (hc.good i).1.le (cos_nonneg_of_mem_Icc ha)
      have hp := (hc.radii i).trans (hc.off i)
      rw [← exp_le_exp,← div_le_div_iff_of_pos_right hp,(hc.good i).expr hp,(hc.good i).expr hp,
        cos_pi_sub,show D q (π-a) = D q a by rw [D,D,sin_pi_sub]]
      unfold q at *
      linarith
    refine ⟨_,_,(hc.axial_mem i (π-a)).1,ord,(hc.axial_mem i a).2,fun x _ => ball x,?_⟩
    change u (site _ t) - u (site _ t) = chord _ _ y
    rw [← he,((hc.good i).sweepH (c i)).value _ ha]
    have hp : phase (c i) q (π-a) = phase (c i) q a := by simp [phase,Y,sin_pi_sub]
    unfold q at hp he ⊢
    simp only [Function.comp_apply,rim,hp,he,eq]
  refine ⟨0,0,le_rfl,le_rfl,hc.pos.le,fun x _ => ?_,?_⟩
  · exact iff_of_false (fun h => hy (horiz_range (hc.radii i) (hc.off i) h))
      (fun h => h.1.not_ge h.2.le)
  exact (sub_self _).trans (if_neg hy).symm

theorem vert_range (hr : 0 < rad) (ho : rad < ‖z‖) (hm : site (-x) y ∈ ball z rad) :
    x ∈ transverse z (rad/‖z‖) '' halfArc := by
  have hc := hr.trans ho
  have hg : Good (rad/‖z‖) := ⟨div_pos hr hc,(div_lt_one hc).mpr ho⟩
  have he := (abs_norm_sub_norm_le (site (-x) y) z).trans_lt
    (show ‖site (-x) y - z‖ < rad by rw [← dist_eq_norm]; exact hm)
  rw [site_norm,abs_lt] at he
  have hl : exp (-x)/‖z‖ ≤ 1 + rad/‖z‖ := by field_simp; linarith
  have hu : 1 + rad/‖z‖ * -1 ≤ exp (-x)/‖z‖ := by field_simp; linarith
  rw [(hg.sweepV z).range,mem_Icc,transverse,transverse,neg_le,le_neg,
    ← exp_le_exp,← exp_le_exp (x := axial _ _ _),← div_le_div_iff_of_pos_right hc]
  constructor
  · rw [hg.expr hc,neg_add_cancel]; simpa [D] using hl
  rw [← div_le_div_iff_of_pos_right hc,hg.expr hc,add_halves]
  simpa [D] using hu

private theorem vert_cos (hr : 0 < rad) (ho : rad < ‖z‖) (a y : ℝ) :
    site (axial z (rad/‖z‖) a) y ∈ ball z rad ↔ cos (Y (rad/‖z‖) a) < cos (y-z.arg) := by
  have hc := hr.trans ho
  let x := axial z (rad/‖z‖) a
  let w := Y (rad/‖z‖) a
  have hd : dist (site x (z.arg+w)) z = rad := mem_sphere.mp (rim_sphere hr ho a)
  have hs := site_dist hc rad x (z.arg+w)
  rw [hd,sub_self,add_sub_cancel_left] at hs
  have zero := (mul_eq_zero.mp hs.symm).resolve_left (sq_pos_of_pos hc).ne'
  have eq : dist (site x y) z ^ 2 - rad^2 = ‖z‖^2 * (2 * (exp x / ‖z‖)) *
      (cos w - cos (y-z.arg)) := by
    rw [site_dist hc]
    linear_combination ‖z‖^2 * zero + ‖z‖^2 * sin_sq_add_cos_sq (y-z.arg) -
      ‖z‖^2 * sin_sq_add_cos_sq w
  change dist (site x y) z < rad ↔ cos w < _
  rw [← sq_lt_sq₀ dist_nonneg hr.le,← sub_neg,eq,← sub_neg (a := cos w)]
  have hp : 0 < ‖z‖^2 * (2 * (exp x / ‖z‖)) := by positivity
  exact ⟨fun h => neg_of_mul_neg_right h hp.le,mul_neg_of_pos_of_neg hp⟩

private theorem arc_window {b w m : ℝ} (hb : b ∈ Ioc m (m+2*π)) (hw : w ∈ Icc 0 (π/2))
    (hm : cos (m-b) ≤ cos w) : m ≤ b-w ∧ b+w ≤ m+2*π ∧
    ∀ y ∈ Icc m (m+2*π), cos w < cos (y-b) ↔ y ∈ Ioo (b-w) (b+w) := by
  have hw' : w ≤ π := by linarith [hw.2,pi_pos]
  have hl : m ≤ b-w := by
    by_contra! hn
    have ht := cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hb.1.le) hw'
      (show b-m < w by linarith)
    rw [← cos_neg (b-m),neg_sub] at ht
    exact ht.not_ge hm
  have hu : b+w ≤ m+2*π := by
    by_contra! hn
    have ht := cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hb.2) hw'
      (show m+2*π-b < w by linarith)
    rw [show m+2*π-b = (m-b)+2*π by ring,cos_add_two_pi] at ht
    exact ht.not_ge hm
  refine ⟨hl,hu,fun y hy => ?_⟩
  have le : |y-b| ≤ 2*π-w := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [← cos_abs (y-b)]
  constructor
  · intro ht
    have lt : |y-b| < w := by
      by_contra! hn
      rcases le_total |y-b| π with h|h
      · exact ht.not_ge (cos_le_cos_of_nonneg_of_le_pi hw.1 h hn)
      rw [← cos_two_pi_sub |y-b|] at ht
      exact ht.not_ge (cos_le_cos_of_nonneg_of_le_pi hw.1 (by linarith) (by linarith))
    exact ⟨by linarith [(abs_lt.mp lt).1],by linarith [(abs_lt.mp lt).2]⟩
  intro ht
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hw'
    (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)

theorem Carpet.seam (hc : Carpet L c r) (t : ℝ) :
    ∃ m, ∀ i, site (-t) m ∉ ball (c i) (r i) := by
  by_cases h : ∃ i, site (-t) 0 ∈ ball (c i) (r i)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨a,_,he⟩ := vert_range (hc.radii i) (hc.off i) hi
    refine ⟨phase (c i) (ratio c r i) (a+π/2),?_⟩
    rw [← he,transverse,neg_neg]
    exact fun j => not_lt.mpr ((hc.rim_mem i (a+π/2)).2.2 j)
  exact ⟨0,not_exists.mp h⟩

theorem Carpet.sectionV (hc : Carpet L c r) (v : ℂ → ℝ) (t m : ℝ)
    (hm : ∀ i, site (-t) m ∉ ball (c i) (r i)) (i : I) :
    SectionData m (m+2*π) (site (-t)) (c i) (r i) v (jumpV (c i) (ratio c r i) v t) := by
  let q := ratio c r i
  by_cases hy : t ∈ transverse (c i) q '' halfArc
  · obtain ⟨a,ha,he⟩ := hy
    let b := toIocMod two_pi_pos m (c i).arg
    let w := Y q (a+π/2)
    have hw : w ∈ Icc 0 (π/2) := by
      refine ⟨arcsin_nonneg.mpr (mul_nonneg (hc.good i).1.le ?_),arcsin_le_pi_div_two _⟩
      rw [sin_add_pi_div_two]; exact cos_nonneg_of_mem_Icc ha
    have hx : -t = axial (c i) q (a+π/2) := by rw [← he,transverse,neg_neg]
    have iff (y) : site (-t) y ∈ ball (c i) (r i) ↔ cos w < cos (y-b) := by
      have ct : cos (y-b) = cos (y-(c i).arg) := by
        unfold b toIocMod
        rw [sub_sub_eq_add_sub,add_sub_right_comm]
        exact cos_periodic.zsmul _ _
      rw [hx,ct]
      exact vert_cos (hc.radii i) (hc.off i) _ _
    obtain ⟨hl,hr,ball⟩ := arc_window (toIocMod_mem_Ioc two_pi_pos m (c i).arg) hw
      (le_of_not_gt fun h => hm i ((iff m).mpr h))
    refine ⟨b-w,b+w,hl,by linarith [hw.1],hr,fun y h => (iff y).trans (ball y h),?_⟩
    have per (x y : ℝ) : site x (b+y) = site x ((c i).arg+y) := by
      unfold b toIocMod
      rw [sub_add_eq_add_sub]
      exact (site_period x).sub_zsmul_eq _
    have flip : π-a+π/2 = 2*π-(a+π/2) := by ring
    have hx' : axial (c i) q (π-a+π/2) = axial (c i) q (a+π/2) := by
      simp [flip,axial,X,D,sin_two_pi_sub,cos_two_pi_sub]
    have hy' : Y q (π-a+π/2) = -w := by simp [w,flip,Y,sin_two_pi_sub]
    change v (site (-t) (b+w)) - v (site (-t) (b-w)) = chord (transverse (c i) q)
      (fun x => v (rim (c i) q (x+π/2))) t
    rw [hx,← he,((hc.good i).sweepV (c i)).value _ ha,sub_eq_add_neg b w,per,per]
    simp only [rim,phase,hx',hy',w]
  refine ⟨m,m,le_rfl,le_rfl,by linarith [pi_pos],fun y _ => ?_,?_⟩
  · exact iff_of_false (fun h => hy (vert_range (hc.radii i) (hc.off i) h))
      (fun h => h.1.not_ge h.2.le)
  exact (sub_self _).trans (if_neg hy).symm

end
end CFMP7.Descent.LogDisk
