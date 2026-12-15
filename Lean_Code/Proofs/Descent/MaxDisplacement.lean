import Lean_Code.Proofs.Local.Opposition

/-! R2 §12. An isometry of a three-dimensional chamber attaining
a maximum of displacement is the identity. At a maximizer there is
a geodesic perpendicular to the displacement, even on a boundary plane.
The proof estimates both of its short halves at once. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7.Spec CFMP7.Descent.Rigidity CFMPA.Kojima Filter Topology Set Real

private theorem perp_three (x y : H) (w : V4) :
    ∃ v, lorentz v v = 1 ∧ lorentz v x.val = 0 ∧ lorentz v y.val = 0 ∧
      lorentz v w = 0 := by
  let row : Fin 3 → V4 := ![x.val,y.val,w]
  let L : V4 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v i => lorentz v (row i)
      map_add' := fun a b => funext (fun _ => lorentz_add ..)
      map_smul' := fun a b => funext (fun _ => lorentz_scale ..) }
  have ne : ¬ Function.Injective L := by
    intro hi
    have H := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [V4,Module.finrank_pi] at H
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨a,b,he,hne⟩ := ne
  let v := a-b
  have H : L v = 0 := by simp [v,he]
  have hv : lorentz v x.val = 0 := congrFun H 0
  have hu : 0 < lorentz v v := (tangent_positive x v hv).1.lt_of_ne (by
    intro hz; exact hne (sub_eq_zero.mp ((tangent_positive x v hv).2 hz.symm)))
  refine ⟨(√(lorentz v v))⁻¹ • v,?_,?_,?_,?_⟩
  · rw [lorentz_scale,lorentz_swap v (_ • _),lorentz_scale,← mul_assoc,← pow_two,
      inv_pow,sq_sqrt hu.le,inv_mul_cancel₀ hu.ne']
  · rw [lorentz_scale,hv,mul_zero]
  · rw [lorentz_scale,show lorentz v y.val = 0 from congrFun H 1,mul_zero]
  · rw [lorentz_scale,show lorentz v w = 0 from congrFun H 2,mul_zero]

variable {W : Type} {n : W → V4}

private theorem segment_at (hn : WallNormals n) (x : wallRegion n) (y : H) :
    ∃ a : ℝ, 1 < a ∧ ∃ u v : wallRegion n,
      lorentz (vec u) (vec x) = -a ∧ vec v = reflectAt x.val u.val ∧
        lorentz (vec u) y.val = a * lorentz (vec x) y.val := by
  have hw : ∃ w : V4, lorentz (vec x) w = 0 ∧ ∀ᶠ z : H in 𝓝 x.val, lorentz z.val w = 0 → z ∈ wallRegion n := by
    by_cases h : x.val ∈ interior (wallRegion n)
    · refine ⟨0,by simp [lorentz],?_⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with z hz
      exact fun _ => hz
    have h' : x.val ∈ frontier (wallRegion n) := ⟨subset_closure x.property,h⟩
    rw [hn.frontier] at h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact ⟨n i,hi,Eventually.of_forall (fun _ hz => hn.boundary.2 i hz)⟩
  obtain ⟨w,hwx,hw⟩ := hw
  obtain ⟨v,hv,hx,hy,hvw⟩ := perp_three x.val y w
  let p (t : ℝ) := cosh t • x.val.val + sinh t • v
  have hp : Continuous p := by unfold p;fun_prop
  have h0 : p 0 = x.val.val := by simp [p]
  have he (t : ℝ) : lorentz (p t) (p t) = -1 := by
    unfold p
    rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val.val (_+_),lorentz_swap v (_+_),
      lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
      lorentz_swap x.val.val v,hx,x.val.property.1,hv]
    nlinarith only [cosh_sq_sub_sinh_sq t]
  have hm : ∀ᶠ t : ℝ in 𝓝 0, ∃ u : wallRegion n, vec u = p t := by
    obtain ⟨A,hA,hAw⟩ := (mem_nhds_induced _ x.val _).mp
      (show {z : H | lorentz z.val w = 0 → z ∈ wallRegion n} ∈ 𝓝 x.val from hw)
    have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < p t 0 :=
      ((continuous_apply _).comp hp).continuousAt.eventually (eventually_gt_nhds
        (by rw [Function.comp_apply,h0];exact x.val.property.2))
    filter_upwards [hpos,(hp.tendsto 0) (by rw [h0];exact hA : A ∈ 𝓝 (p 0))] with t ht ht'
    let z : H := ⟨p t,he t,ht⟩
    refine ⟨⟨z,hAw (show z ∈ Subtype.val ⁻¹' A from ht') ?_⟩,rfl⟩
    change lorentz (p t) w = 0
    rw [show p t = cosh t • vec x + sinh t • v from rfl,lorentz_add,
      lorentz_scale,lorentz_scale,hwx,hvw];ring
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∃ u : wallRegion n, vec u = p (-t) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using (continuous_neg.tendsto (0 : ℝ))).eventually hm
  obtain ⟨t,ht,⟨u,hu⟩,z,hz⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((hm.and hh).filter_mono nhdsWithin_le_nhds)).exists
  have hux : lorentz (vec u) (vec x) = -cosh t := by
    rw [hu];change lorentz (cosh t • x.val.val + sinh t • v) x.val.val = _
    rw [lorentz_add,lorentz_scale,lorentz_scale,hx,x.val.property.1];ring
  refine ⟨cosh t,by rw [← cosh_zero];exact cosh_strictMonoOn (show (0:ℝ) ≤ 0 from le_rfl) ht.le ht,u,z,hux,?_,?_⟩
  · change vec z = (-2*lorentz (vec u) (vec x)) • vec x + (-1:ℝ) • vec u
    rw [hux,hu,hz]
    unfold p vec
    rw [cosh_neg,sinh_neg];module
  · rw [hu];unfold p vec
    rw [lorentz_add,lorentz_scale,lorentz_scale,hy];ring

private theorem lor_add (x y z : V4) : lorentz x (y+z) = lorentz x y + lorentz x z := by
  rw [lorentz_swap x _,lorentz_add,lorentz_swap y x,lorentz_swap z x]

private theorem lor_smul (x y : V4) (a : ℝ) : lorentz x (a • y) = a * lorentz x y := by
  rw [lorentz_swap x _,lorentz_scale,lorentz_swap]

private theorem midpoint (x y u w : H) (a : ℝ) (ha : 1 < a)
    (hu : lorentz u.val x.val = -a) (hw : lorentz w.val y.val = -a)
    (he : lorentz u.val y.val = a * lorentz x.val y.val)
    (hu' : lorentz x.val y.val ≤ lorentz u.val w.val)
    (hv' : lorentz x.val y.val ≤ lorentz (reflectAt x u) (reflectAt y w)) :
    1 ≤ lorentz x.val y.val + 2 := by
  let d := u.val + (-a) • x.val + (-1:ℝ) • (w.val + (-a) • y.val)
  have hd : lorentz d y.val = 0 := by
    simp only [d,lorentz_add,lorentz_scale,he,hw,y.property.1]
    ring
  have H := (tangent_positive y d hd).1
  simp only [d,lorentz_add,lorentz_scale,lor_add,lor_smul,
    lorentz_swap y.val x.val,lorentz_swap x.val u.val,lorentz_swap w.val u.val,
    lorentz_swap y.val u.val,lorentz_swap w.val x.val,lorentz_swap y.val w.val,
    hu,hw,x.property.1,y.property.1,u.property.1,w.property.1] at H
  simp only [reflectAt,lorentz_add,lorentz_scale,lor_add,lor_smul,hu,hw] at hv'
  have he' : 0 ≤ (a^2-1)*(lorentz x.val y.val+1) := by
    linarith only [H,hu',hv']
  have hh := nonneg_of_mul_nonneg_right he' (by nlinarith : 0 < a^2-1)
  linarith

theorem maximal_displacement (hn : WallNormals n) (g : wallRegion n → wallRegion n)
    (iso : ∀ a b, lorentz (vec (g a)) (vec (g b)) = lorentz (vec a) (vec b))
    (x : wallRegion n)
    (hmax : ∀ y, lorentz (vec x) (vec (g x)) ≤ lorentz (vec y) (vec (g y))) :
    ∀ z, g z = z := by
  obtain ⟨a,ha,u,v,hu,hv,he⟩ := segment_at hn x (g x).val
  have hv' : vec (g v) = reflectAt (g x).val (g u).val := by
    apply reflect_unique
    · exact (iso _ _).trans ((congrArg (fun w => lorentz w (vec x)) hv).trans
        ((reflect_facts x.val u.val).1.trans (iso u x).symm))
    · change lorentz (vec (g v)) (vec (g u)) = 1 - 2*lorentz (vec (g u)) (vec (g x)) ^ 2
      rw [iso,iso,hv]
      exact (reflect_facts x.val u.val).2.1
  have H := hmax v
  rw [hv,hv'] at H
  have e := midpoint x.val (g x).val u.val (g u).val a ha hu ((iso _ _).trans hu) he (hmax u) H
  intro z
  have ht := hmax z
  change 1 ≤ lorentz (vec x) (vec (g x)) + 2 at e
  have hz : -lorentz z.val.val (g z).val.val = 1 := by
    change -lorentz (vec z) (vec (g z)) = 1
    have H' : 1 ≤ -lorentz (vec z) (vec (g z)) := product_one z.val (g z).val
    linarith
  apply Subtype.ext
  apply identifyH.injective
  apply dist_eq_zero.mp
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (show (0:ℝ) ≤ 0 from le_rfl)
  change cosh (hypDist (g z).val z.val) = _
  rw [(hyp_distance _ _).2,lorentz_swap,hz,cosh_zero]

end CFMPA.Descent.Marking
