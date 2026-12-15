import Lean_Code.Proofs.Sharp.Model
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! R2 Lemma 7.2. Recover the coordinate map from distances to three
reference points, then obtain the metric tensor by taking chord limits. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology

private def distRef (u : H) (z : XY) :=
  ((z.1-u.val.1)^2+z.2^2+u.val.2^2)/(2*z.2*u.val.2)

private theorem distRef_diff (u : H) {z : XY} (hz : 0 < z.2) :
    DifferentiableAt ℝ (distRef u) z := by
  have hp := u.property
  unfold distRef
  fun_prop (disch := positivity)

private def refPt (a : ℝ) : H := ⟨(a,1),zero_lt_one⟩

private theorem recover (z : H) :
    D z (refPt (-1)) + D z (refPt 1) - 2*D z (refPt 0) = 1/z.val.2 ∧
    (D z (refPt (-1)) - D z (refPt 1))/2 = z.val.1/z.val.2 := by
  have hp := z.property
  simp only [D,refPt]
  constructor <;> field_simp <;> ring

private theorem smooth (γ : H → H) (h : ∀ z w, D (γ z) (γ w) = D z w)
    (hs : Function.Surjective γ) :
    ∃ g : XY → XY, (∀ z : H, g z.val = (γ z).val) ∧ ∀ z, 0 < z.2 → DifferentiableAt ℝ g z := by
  obtain ⟨u,hu⟩ := hs (refPt (-1))
  obtain ⟨v,hv⟩ := hs (refPt 1)
  obtain ⟨w,hw⟩ := hs (refPt 0)
  let a := fun z => distRef u z + distRef v z - 2*distRef w z
  let b := fun z => (distRef u z - distRef v z)/2
  have data (z : H) : a z.val = 1/(γ z).val.2 ∧ b z.val = (γ z).val.1/(γ z).val.2 := by
    change D z u + D z v - 2*D z w = _ ∧ (D z u - D z v)/2 = _
    rw [← h z u,← h z v,← h z w,hu,hv,hw]
    exact recover _
  refine ⟨fun z => (b z/a z,1/a z),?_,?_⟩
  · intro z
    have hp := (γ z).property
    apply Prod.ext <;> simp only [(data z).1,(data z).2] <;> field_simp
  intro z hz
  have h₁ : a z ≠ 0 := (data ⟨z,hz⟩).1.symm ▸ one_div_ne_zero (γ ⟨z,hz⟩).property.ne'
  have ha := ((distRef_diff u hz).add (distRef_diff v hz)).sub ((distRef_diff w hz).const_mul 2)
  have hb : DifferentiableAt ℝ b z := by
    have hu := distRef_diff u hz
    have hv := distRef_diff v hz
    unfold b
    fun_prop
  change DifferentiableAt ℝ a z at ha
  fun_prop (disch := assumption)

private def size2 (x : XY) := x.1^2+x.2^2

private theorem scale (x y : H) : size2 (y.val-x.val) =
    2*(D y x - 1)*x.val.2*y.val.2 := by
  have hx := x.property
  have hy := y.property
  simp only [size2,D,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

private theorem chord (γ : H → H) (h : ∀ z w, D (γ z) (γ w) = D z w)
    (g : XY → XY) (hg : ∀ z : H, g z.val = (γ z).val)
    (x y : XY) (hx : 0 < x.2) (hy : 0 < y.2) :
    size2 (g y-g x) * (x.2*y.2) = size2 (y-x) * ((g x).2*(g y).2) := by
  let u : H := ⟨x,hx⟩
  let v : H := ⟨y,hy⟩
  change size2 (g v.val-g u.val) * (u.val.2*v.val.2) =
    size2 (v.val-u.val) * ((g u.val).2*(g v.val).2)
  rw [hg,hg,scale,scale,h]
  ring

private theorem size_smul (v : XY) (t : ℝ) : size2 (t • v) = t^2 * size2 v := by
  simp [size2,mul_pow,mul_add]

private theorem tensor_aux (γ : H → H) (h : ∀ z w, D (γ z) (γ w) = D z w)
    (g : XY → XY) (hg : ∀ z : H, g z.val = (γ z).val)
    (x : XY) (hx : 0 < x.2) (hd : DifferentiableAt ℝ g x) (v : XY) :
    size2 (fderiv ℝ g x v) * (x.2*x.2) = size2 v * ((g x).2*(g x).2) := by
  let p := fun t : ℝ => x+t • v
  have dp : HasDerivAt p v 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have p0 : p 0 = x := by simp [p]
  have dg : HasDerivAt (g ∘ p) (fderiv ℝ g x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dp p0.symm
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (g (p t) - g x)) (𝓝[≠] 0) (𝓝 (fderiv ℝ g x v)) := by
    simpa only [zero_add,Function.comp_apply,p0] using dg.tendsto_slope_zero
  have tp : Tendsto p (𝓝[≠] 0) (𝓝 x) := p0 ▸ dp.continuousAt.continuousWithinAt
  have tg := hd.continuousAt.tendsto.comp tp
  have hsize : Continuous size2 := by unfold size2; fun_prop
  have tl := (hsize.continuousAt.tendsto.comp hs).mul (tendsto_const_nhds (x:=x.2) |>.mul (continuous_snd.continuousAt.tendsto.comp tp))
  have tr := (tendsto_const_nhds (x:=size2 v) |>.mul
    (tendsto_const_nhds (x:=(g x).2) |>.mul (continuous_snd.continuousAt.tendsto.comp tg)))
  apply tendsto_nhds_unique_of_eventuallyEq tl tr
  filter_upwards [self_mem_nhdsWithin, (continuous_snd.continuousAt.tendsto.comp tp).eventually (Ioi_mem_nhds hx)] with t ht hy
  change t ≠ 0 at ht
  change size2 (t⁻¹ • (g (p t)-g x)) * (x.2*(p t).2) =
    size2 v*((g x).2*(g (p t)).2)
  rw [size_smul,mul_assoc,chord γ h g hg x (p t) hx hy,show p t - x = t • v by simp [p],size_smul]
  field_simp

theorem isometric (γ : H → H) (h : ∀ z w, D (γ z) (γ w) = D z w)
    (hs : Function.Surjective γ) :
    ∃ g : XY → XY, IsometricOn g {z | 0 < z.2} ∧ ∀ z : H, g z.val = (γ z).val := by
  obtain ⟨g,hg,hd⟩ := smooth γ h hs
  refine ⟨g,?_,hg⟩
  intro x hx
  change 0 < x.2 at hx
  have hy : 0 < (g x).2 := by rw [hg ⟨x,hx⟩]; exact (γ _).property
  refine ⟨hx,hy,hd x hx,?_⟩
  intro u v
  have h1 := tensor_aux γ h g hg x hx (hd x hx) u
  have h2 := tensor_aux γ h g hg x hx (hd x hx) v
  have h3 := tensor_aux γ h g hg x hx (hd x hx) (u+v)
  simp only [map_add,size2,Prod.fst_add,Prod.snd_add] at h1 h2 h3
  unfold metricAt
  field_simp
  linear_combination (h3-h1-h2)/2

end CFMPA.Dir

