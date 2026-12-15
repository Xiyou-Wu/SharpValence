import Lean_Code.Proofs.Quant.ProjectedTurn
import Lean_Code.Proofs.Descent.Interpolation
import Lean_Code.Foundations.Descent.IdealAction

/-! R2 §4. In the aligned hyperboloid coordinates, the forward endpoint
of the ray through x from o has null representative x - exp(-d(o,x)) o.
For the whole path of observers, both forbidden rays meet the chamber
only below one fixed height. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Descent.Marking Set Filter Topology
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def mid : H := ⟨Frame.pole,by change -(1*1:ℝ)+0*0+0*0+0*0 = -1 ∧ (0:ℝ) < 1; norm_num⟩
def rayCoeff (o x : H) := exp (-hypDist x o)
def endVec (o x : H) := x.val + (-rayCoeff o x) • o.val

theorem rayCoeff_pos (o x : H) : 0 < rayCoeff o x := exp_pos _
theorem rayCoeff_le (o x : H) : rayCoeff o x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (hyp_distance _ _).1)

theorem end_null (o x : H) : lorentz (endVec o x) (endVec o x) = 0 := by
  have E := (hyp_distance x o).2
  rw [cosh_eq] at E
  have e : exp (hypDist x o) * rayCoeff o x = 1 := by rw [rayCoeff,← exp_add]; simp
  unfold endVec
  rw [lorentz_add,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap o.val (_+_),
    lorentz_add,lorentz_scale,lorentz_add,lorentz_scale,lorentz_swap o.val x.val,
    x.property.1,o.property.1]
  change (exp (hypDist x o) + rayCoeff o x) / 2 = _ at E
  linear_combination -2 * rayCoeff o x * E + e

theorem end_future {o x : H} (hne : x ≠ o) : 0 < endVec o x 0 := by
  have h : 0 < hypDist x o := dist_pos.mpr (identifyH.injective.ne hne)
  have he : rayCoeff o x < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos h)
  have ht : lorentz (endVec o x) o.val < 0 := by
    rw [endVec,lorentz_add,lorentz_scale,o.property.1]
    linarith [product_one x o]
  have ne : endVec o x ≠ 0 := by
    intro e
    rw [e] at ht
    simp [lorentz] at ht
  obtain ⟨hu,heq⟩ := direction_unit (end_null o x) ne
  rw [heq,lorentz_scale] at ht
  exact pos_of_mul_neg_left ht ((light_sign o.property.1 hu).mp o.property.2).le

theorem end_cont {Z : Type*} [TopologicalSpace Z] {o x : Z → H} (ho : Continuous o)
    (hx : Continuous x) : Continuous (fun z => endVec (o z) (x z)) := by
  have hd : Continuous (fun z => hypDist (x z) (o z)) :=
    (identifyH_continuous.comp hx).dist (identifyH_continuous.comp ho)
  exact hx.subtype_val.add (hd.neg.rexp.neg.smul ho.subtype_val)

variable (p : Poles n a b)

def view (o x : H) := p.screen (endVec o x)

theorem view_mid (x : H) : p.view mid x = p.screen x.val := by
  simp [view,screen,endVec,mid,Frame.pole,rayOf]

theorem view_cont {Z : Type*} [TopologicalSpace Z] {o x : Z → H} (ho : Continuous o)
    (hx : Continuous x) (h : ∀ z, rayOf (endVec (o z) (x z)) ≠ 0) :
    Continuous (fun z => p.view (o z) (x z)) := by
  let q (z) := endVec (o z) (x z)
  have hq : Continuous q := end_cont ho hx
  have hc : Continuous (fun z => rayOf (q z)) := by
    have e : (fun z => rayOf (q z)) = fun z => (q z 1 : ℂ) + (q z 2 : ℂ)*Complex.I := by
      funext i; apply Complex.ext <;> simp [rayOf]
    rw [e]; fun_prop
  have hne (z) : √(q z 1 ^ 2 + q z 2 ^ 2 + q z 3 ^ 2) + q z 3 ≠ 0 := by
    intro ez
    have hh := p.screen_pos (show rayOf (q z) ≠ 0 from h z)
    simp [ez] at hh
  exact Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (show Continuous (fun z => √(q z 1 ^ 2 + q z 2 ^ 2 + q z 3 ^ 2) + q z 3) by fun_prop) hne)) hc

theorem view_ne {o x : H} (h : rayOf (endVec o x) ≠ 0) : p.view o x ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (p.screen_pos h).ne') h

def Inside (o : H) := ∀ i, lorentz o.val (p.vec i) < 0

theorem mid_inside (hn : WallNormals n) : p.Inside mid := by
  intro i
  have ht : 0 < p.vec i 0 := by
    by_cases h : i = a
    · subst i; exact p.time
    by_cases k : i = b
    · subst i; unfold vec; rw [← p.aligned.5]; exact p.time
    obtain ⟨u,v⟩ := p.off_sep hn (c := i) ⟨h,k⟩
    linarith
  simpa [mid,lorentz,Frame.pole] using ht

theorem arc_inside (hn : WallNormals n) {o : H} (ho : p.Inside o) (s : I) :
    p.Inside (arc s mid o) := by
  intro i
  change lorentz (CFMP7.Descent.Rigidity.normalize (CFMPA.Descent.Marking.chord s mid o)) _ < 0
  rw [CFMP7.Descent.Rigidity.normalize,lorentz_scale]
  apply mul_neg_of_pos_of_neg (inv_pos.mpr (sqrt_pos.mpr (neg_pos.mpr (chord_norm _ _ _))))
  rw [CFMPA.Descent.Marking.chord,lorentz_add,lorentz_scale,lorentz_scale]
  rcases s.property.1.eq_or_lt with e|e
  · rw [← e,zero_mul,add_zero,sub_zero,one_mul]; exact p.mid_inside hn i
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) (p.mid_inside hn i).le)
    (mul_neg_of_pos_of_neg e (ho i))

theorem arc_cont (o : H) : Continuous (fun s : I => arc s mid o) := by
  let v (s : I) := CFMPA.Descent.Marking.chord s mid o
  have hv : Continuous v := by unfold v CFMPA.Descent.Marking.chord; fun_prop
  have hl : Continuous (fun z => lorentz (v z) (v z)) := by unfold lorentz;fun_prop
  have hu : Continuous (fun z => CFMP7.Descent.Rigidity.normalize (v z)) :=
    (hl.neg.sqrt.inv₀ (fun z => (Real.sqrt_pos.mpr
      (neg_pos.mpr (chord_norm z mid o))).ne')).smul hv
  exact hu.subtype_mk _

theorem wall_re (hn : WallNormals n) (hc : Off a b c) {o x : H}
    (ho : p.Inside o) (hx : x ∈ plane (p.vec c)) :
    0 < (p.view o x / p.z c).re := by
  let q := endVec o x
  have he : x ≠ o := by intro e; subst x; exact (ho c).ne hx
  have ht : 0 < q 0 := end_future he
  have hz : 0 < lorentz q (p.vec c) := by
    change lorentz x.val (p.vec c) = 0 at hx
    unfold q endVec
    rw [lorentz_add,lorentz_scale,hx,zero_add]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (rayCoeff_pos _ _)) (ho _)
  have ht₃ : |q 3| ≤ q 0 := by
    have H := end_null o x
    change lorentz q q = 0 at H
    unfold lorentz at H
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q 1),sq_nonneg (q 2)]
  obtain ⟨hl,hu⟩ := p.off_sep hn hc
  have h : 0 < q 1 * p.vec c 1 + q 2 * p.vec c 2 := by
    unfold lorentz at hz
    linarith only [hz,mul_nonneg hl.le (sub_nonneg.mpr (abs_le.mp ht₃).2),
      mul_nonneg hu.le (by linarith [(abs_le.mp ht₃).1] : 0 ≤ q 0+q 3)]
  have hq : rayOf q ≠ 0 := by
    intro e
    have h1 : q 1 = 0 := congrArg Complex.re e
    have h2 : q 2 = 0 := congrArg Complex.im e
    simp [h1,h2] at h
  have hu' : p.z c ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (p.radius_pos hn _).ne')
    intro e
    have h1 : p.vec c 1 = 0 := congrArg Complex.re e
    have h2 : p.vec c 2 = 0 := congrArg Complex.im e
    simp [h1,h2] at h
  rw [Complex.div_re,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hu')
  change 0 < (p.screen q).re * (p.z c).re + (p.screen q).im * (p.z c).im
  simp only [screen,z,center,ray,rayOf,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  convert mul_pos (mul_pos (p.screen_pos hq) (p.radius_pos hn c)) h using 1
  ring

def poleGap := p.vec a 3 - p.vec a 0
def cutoff (o : H) :=
  o.val 0 + max (-lorentz o.val (p.vec a)) (-lorentz o.val (p.vec b)) / p.poleGap

theorem poleData :
    0 < p.poleGap ∧ p.vec b 0 = p.vec a 0 ∧ p.vec b 3 = -p.vec a 3 ∧
    p.vec a 1 = 0 ∧ p.vec a 2 = 0 ∧ p.vec b 1 = 0 ∧ p.vec b 2 = 0 := by
  have hh : Ball.Aligned (p.vec a) (p.vec b) := p.aligned
  obtain ⟨hx,hy,⟨a1,a2,b1,b2⟩,⟨h0,h1⟩,he⟩ := hh
  simp [lorentz,a1,a2,b1,b2,← he] at hx hy
  exact ⟨by unfold poleGap; nlinarith,he.symm,by nlinarith,a1,a2,b1,b2⟩

theorem long_ray {o x : H} (ho : p.Inside o) (hx : x ∈ wallRegion p.vec)
    (ht : p.cutoff o < x.val 0) : rayOf (endVec o x) ≠ 0 := by
  intro e
  obtain ⟨hg,h0,h3,a1,a2,b1,b2⟩ := p.poleData
  let q := endVec o x
  have h1 : q 1 = 0 := congrArg Complex.re e
  have h2 : q 2 = 0 := congrArg Complex.im e
  have hl : lorentz q q = 0 := end_null o x
  unfold lorentz at hl
  have alt : q 3 = q 0 ∨ q 3 = -q 0 := sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [h1,h2] at hl; linarith)
  have hm : max (-lorentz o.val (p.vec a)) (-lorentz o.val (p.vec b)) <
      (x.val 0-o.val 0)*p.poleGap := (div_lt_iff₀ hg).mp (by unfold cutoff at ht; linarith)
  have hlt : max (-lorentz o.val (p.vec a)) (-lorentz o.val (p.vec b)) < q 0*p.poleGap := by
    apply hm.trans_le
    apply mul_le_mul_of_nonneg_right _ hg.le
    change _ ≤ x.val 0 + (-rayCoeff o x)*o.val 0
    linarith [mul_le_mul_of_nonneg_right (rayCoeff_le o x) o.property.2.le]
  have low (i) : lorentz q (p.vec i) ≤ -lorentz o.val (p.vec i) := by
    unfold q endVec
    rw [lorentz_add,lorentz_scale]
    linarith [hx i,mul_le_mul_of_nonpos_right (rayCoeff_le o x) (ho i).le]
  rcases alt with he|he
  · have H := lt_of_le_of_lt (low a) (max_lt_iff.mp hlt).1
    unfold lorentz poleGap at H
    rw [a1,a2,he] at H
    linarith
  · have H := lt_of_le_of_lt (low b) (max_lt_iff.mp hlt).2
    unfold lorentz poleGap at H
    rw [b1,b2,he,h0,h3] at H
    linarith

theorem uniform_cutoff (o : H) : ∃ R : ℝ, ∀ s : I, p.cutoff (arc s mid o) ≤ R := by
  have h : Continuous p.cutoff := ((continuous_apply _).comp continuous_subtype_val).add
    (((continuous_wall _).neg.max (continuous_wall _).neg).div_const _)
  obtain ⟨R,hR⟩ := (isCompact_range (h.comp (arc_cont o))).bddAbove
  exact ⟨R,fun s => hR ⟨s,rfl⟩⟩

end CFMPA.Quant.Axis.Poles
