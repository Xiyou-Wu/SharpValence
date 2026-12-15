import Lean_Code.Foundations.Descent.WallStepChart

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Visual Filter Topology

private theorem choose_center {K : Set H} (conv : Convex ℝ (klein '' K))
    {x y z : H} (hx : x ∈ K) (hz : z ∈ K) (base : H) {bound : ℝ} (pos : 0 < bound)
    (small : R x y + R z y ≤ bound * R x z) (far : 2 ≤ C x z) (away : 2 ≤ C y base) :
    ∃ mid ∈ K, 1/9 * (C mid x*C mid z) ≤ C x z - 1 ∧
      1/(16*bound*(base.val 0)^2) * (C mid y*C mid base) ≤ C y base - 1 := by
  obtain ⟨mid,hm,scale,hp,low,eq⟩ := middle conv hx hz
  have px := x.property.2
  have pz := z.property.2
  have py := y.property.2
  have pb := base.property.2
  have rxz := Rpos x z
  have mx : scale * C mid x ≤ 3*R x z*x.val 0 := by
    rw [eq,Rsymm z x]; exact mul_le_mul_of_nonneg_right (by linarith [Rdiag x z]) px.le
  have mz : scale * C mid z ≤ 3*R x z*z.val 0 := by
    rw [eq]; exact mul_le_mul_of_nonneg_right (by linarith [Rdiag z x,Rsymm z x]) pz.le
  have my : scale * C mid y ≤ bound*R x z*y.val 0 := by
    rw [eq]; exact mul_le_mul_of_nonneg_right small py.le
  have mb : scale * C mid base ≤ 8*base.val 0 := by
    rw [eq]; exact mul_le_mul_of_nonneg_right (by linarith [Rup x base,Rup z base]) pb.le
  have cx := cpos mid x
  have cy := cpos mid y
  have cz := cpos mid z
  have cb := cpos mid base
  refine ⟨mid,hm,?_,?_⟩
  · have upper : 2 * R x z * (C mid x*C mid z) ≤ 9*R x z*C x z := by
      calc
        _ ≤ scale^2 * (C mid x*C mid z) := by gcongr
        _ = (scale*C mid x)*(scale*C mid z) := by ring
        _ ≤ (3*R x z*x.val 0)*(3*R x z*z.val 0) := by gcongr
        _ = _ := by rw [← Rmul x z]; ring
    have h : 2 * (C mid x*C mid z) ≤ 9*C x z := by
      apply le_of_mul_le_mul_left _ rxz
      linarith only [upper]
    linarith only [h,far]
  · have upper : 2 * R x z * (C mid y*C mid base) ≤ 16*R x z*bound*(base.val 0)^2*C y base := by
      calc
        _ ≤ scale^2 * (C mid y*C mid base) := by gcongr
        _ = (scale*C mid y)*(scale*C mid base) := by ring
        _ ≤ (bound*R x z*y.val 0)*(8*base.val 0) := by gcongr
        _ ≤ (bound*R x z*(2*base.val 0*C y base))*(8*base.val 0) := by
          have hy := (cheight y base).1
          gcongr
        _ = _ := by ring
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ rxz
    linarith only [upper,mul_le_mul_of_nonneg_left away
      (show 0 ≤ R x z*bound*(base.val 0)^2 by positivity)]

private theorem compare {x y z base mid : H} {first second : ℝ}
    (positive : 0 < first) (positive' : 0 < second)
    (h1 : first * (C mid x * C mid z) ≤ C x z - 1)
    (h2 : second * (C mid y * C mid base) ≤ C y base - 1) :
    R x y ≤ (64 * (base.val 0)^2 / (first*second)) * R x z := by
  have px := x.property.2
  have pz := z.property.2
  have py := y.property.2
  have pb := base.property.2
  have pm := mid.property.2
  have cx := cpos mid x
  have cy := cpos mid y
  have cz := cpos mid z
  have cb := cpos mid base
  have cz' : z.val 0 ≤ 2*(2*base.val 0*C mid base)*C mid z := by
    have hn := (cheight z mid).1
    rw [csymm] at hn
    exact hn.trans (by have := (cheight mid base).1; gcongr)
  have a1 : first * (C mid x * C mid z) ≤ C x z := by linarith
  have a2 : second * (C mid y * C mid base) ≤ 4*y.val 0*base.val 0 := by linarith [(cheight y base).2]
  have cp := cpos x y
  have czx := cpos x z
  unfold R
  field_simp
  calc
    _ ≤ (4*C mid x*C mid y) * first * second * (2*(2*base.val 0*C mid base)*C mid z) := by
      have := upper mid x y
      convert mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this positive.le)
        positive'.le) cz' pz.le (by positivity) using 1
    _ = 16*base.val 0*(first*(C mid x*C mid z))*(second*(C mid y*C mid base)) := by ring
    _ ≤ 16*base.val 0*C x z*(4*y.val 0*base.val 0) := by gcongr
    _ = _ := by ring

private theorem ratio_limit {x y : ℕ → H} {a b : Space} (ha : ∑ j, a j^2 = 1) (hb : ∑ j, b j^2 = 1)
    (hx : Tendsto (klein ∘ x) atTop (𝓝 a)) (hy : Tendsto (klein ∘ y) atTop (𝓝 b)) :
    Tendsto (fun i => R (x i) (y i)) atTop (𝓝 (chordSq a b / 2)) := by
  have cont : Continuous (fun pair : Space × Space => 1 - ∑ j, pair.1 j * pair.2 j) := by fun_prop
  have target : chordSq a b / 2 = 1 - ∑ j, a j * b j := by
    rw [chord_pair ha hb,Fin.sum_univ_three]
    change -2 * (-(1*1) + a 0*b 0 + a 1*b 1 + a 2*b 2) / 2 = _
    ring
  rw [target]
  refine ((cont.tendsto (a,b)).comp (hx.prodMk_nhds hy)).congr fun i => ?_
  change 1 - ∑ j, klein (x i) j * klein (y i) j = _
  rw [R,C,klein_cosh hyp_distance,mul_div_cancel_right₀ _ (mul_pos (x i).property.2 (y i).property.2).ne']

private theorem inv_limit {x : ℕ → H} {a : Space} (ha : ∑ j, a j^2 = 1)
    (hx : Tendsto (klein ∘ x) atTop (𝓝 a)) : Tendsto (fun i => 1/(x i).val 0) atTop (𝓝 0) := by
  have cont : Continuous sqNorm := by unfold sqNorm; fun_prop
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub ((cont.tendsto a).comp hx)).sqrt
  rw [show sqNorm a = 1 from ha,sub_self,sqrt_zero] at ht
  refine ht.congr fun i => ?_
  simp only [Function.comp_apply,norm_klein,sub_sub_cancel]
  rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq (x i).property.2.le]

variable {K : Set H} {d : H → H → ℝ} {f : H → H} {L : ℝ}

theorem visual_control (hd : Distance d) (conv : Convex ℝ (klein '' K)) {base : H} (inside : base ∈ K)
    (onto : f '' K = K) (hL : 1 ≤ L) (bounds : LipschitzBounds d K f L)
    {ext : ideal K → ideal K} (he : ExtendsTo K f ext) (bound : ℝ) (pos : 0 < bound) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ a b c : ideal K,
      chordSq a.val b.val + chordSq c.val b.val < bound * chordSq a.val c.val →
      chordSq (ext a).val (ext b).val ≤ constant * chordSq (ext a).val (ext c).val := by
  have pb := base.property.2
  obtain ⟨first,p1,separate1⟩ := separate hd hL (η := 1/9) (by norm_num)
  obtain ⟨second,p2,separate2⟩ := separate hd hL (η := 1/(16*bound*(base.val 0)^2)) (by positivity)
  let cap := 64*((f base).val 0)^2 / (first*second)
  refine ⟨cap,by unfold cap; have := (f base).property.2; positivity,?_⟩
  intro a b c small
  obtain ⟨x,mx,hx⟩ := approx_ideal a.property
  obtain ⟨y,my,hy⟩ := approx_ideal b.property
  obtain ⟨z,mz,hz⟩ := approx_ideal c.property
  have ab := ratio_limit a.property.2 b.property.2 hx hy
  have cb := ratio_limit c.property.2 b.property.2 hz hy
  have ac := ratio_limit a.property.2 c.property.2 hx hz
  have near := (ab.add cb).eventually_lt (ac.const_mul bound) (by linarith only [small])
  have gap : 0 < chordSq a.val c.val / 2 := by
    have nn (u v : Space) : 0 ≤ chordSq u v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := (add_nonneg (nn a.val b.val) (nn c.val b.val)).trans_lt small
    exact half_pos (pos_of_mul_pos_right h pos.le)
  have high := ((inv_limit a.property.2 hx).mul (inv_limit c.property.2 hz)).const_mul 2
  rw [mul_zero,mul_zero] at high
  have away := ((inv_limit b.property.2 hy).const_mul (4*base.val 0))
  rw [mul_zero] at away
  have hx' := he a x mx hx
  have hy' := he b y my hy
  have hz' := he c z mz hz
  have ab' := ratio_limit (ext a).property.2 (ext b).property.2 hx' hy'
  have ac' := ratio_limit (ext a).property.2 (ext c).property.2 hx' hz'
  suffices chordSq (ext a).val (ext b).val / 2 ≤ cap * (chordSq (ext a).val (ext c).val / 2) by
    linarith only [this]
  apply le_of_tendsto_of_tendsto ab' (ac'.const_mul cap)
  filter_upwards [near,high.eventually_lt ac gap,away.eventually (eventually_lt_nhds zero_lt_one)]
    with i close far tall
  have far' : 2 ≤ C (x i) (z i) := by
    have px := (x i).property.2
    have pz := (z i).property.2
    unfold R at far
    field_simp at far
    exact far.le
  have tall' : 2 ≤ C (y i) base := by
    have py := (y i).property.2
    field_simp at tall
    apply le_of_mul_le_mul_left _ (show 0 < 2 * base.val 0 by positivity)
    linarith only [tall,(cheight (y i) base).1]
  obtain ⟨mid,hm,hh,hb⟩ := choose_center conv (mx i) (mz i) base pos close.le far' tall'
  exact compare p1 p2 (separate1 _ _ conv onto bounds mid hm _ (mx i) _ (mz i) hh)
    (separate2 _ _ conv onto bounds mid hm _ (my i) base inside hb)

end CFMP7.Descent.Rigidity.WallStep
