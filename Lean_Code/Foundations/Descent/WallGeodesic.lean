import Lean_Code.Foundations.Descent.WalledLimit

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Hyperbolic Real
noncomputable section

private theorem sinh_pos_aux {t : ℝ} (h : 0 < t) : 0 < sinh t := by
  rw [sinh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem sinh_nn_aux {t : ℝ} (h : 0 ≤ t) : 0 ≤ sinh t := by
  rcases h.eq_or_lt with h|h
  · rw [← h,sinh_zero]
  · exact (sinh_pos_aux h).le

private theorem arc_form (x y : H) (D : ℝ) (hd : 0 < D)
    (he : cosh D = -lorentz x.val y.val) :
    ∃ v : V4, lorentz v v = 1 ∧ lorentz v x.val = 0 ∧
      ∀ t : ℝ, cosh t • x.val + sinh t • v =
        (sinh (D-t)/sinh D) • x.val + (sinh t/sinh D) • y.val := by
  let w := y.val + (-cosh D) • x.val
  have wx : lorentz w x.val = 0 := by
    unfold w
    rw [lorentz_add,lorentz_scale,lorentz_swap y.val x.val,x.property.1,he]
    ring
  have ww : lorentz w w = sinh D ^ 2 := by
    conv_lhs => arg 1; unfold w
    rw [lorentz_add,lorentz_scale,lorentz_swap x.val w,wx,lorentz_swap y.val w]
    unfold w
    rw [lorentz_add,lorentz_scale,y.property.1,sinh_sq,he]
    ring
  have hs := sinh_pos_aux hd
  refine ⟨(sinh D)⁻¹ • w,?_,by rw [lorentz_scale,wx,mul_zero],?_⟩
  · rw [lorentz_scale,lorentz_swap w (_ • _),lorentz_scale,ww]
    field_simp
  · intro t
    unfold w
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sinh_sub]
    field_simp
    ring

private theorem unit_arc {x : H} {v : V4} (h : lorentz v v = 1) (hx : lorentz v x.val = 0)
    (t s : ℝ) :
    -lorentz (cosh t • x.val+sinh t • v) (cosh s • x.val+sinh s • v) = cosh (t-s) := by
  rw [lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.val (_+_),lorentz_swap v (_+_),
    lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_scale,lorentz_scale,
    lorentz_swap x.val v,hx,x.property.1,h,cosh_sub]
  ring

variable {I : Type} {n : I → V4}

theorem wall_geodesic {x y : H} (hx : x ∈ wallRegion n) (hy : y ∈ wallRegion n)
    (hne : x ≠ y) :
    ∃ γ : ℝ → H, γ 0 = x ∧ γ (hypDist x y) = y ∧
      (∀ t ∈ Set.Icc 0 (hypDist x y), γ t ∈ wallRegion n) ∧
      ∀ t s, hypDist (γ t) (γ s) = |t-s| := by
  let D := hypDist x y
  have hd : 0 < D := dist_pos.mpr (show identifyH x ≠ identifyH y from identifyH.injective.ne hne)
  obtain ⟨v,hv,hvx,he⟩ := arc_form x y D hd (hyp_distance _ _).2
  let w (t : ℝ) := cosh t • x.val+sinh t • v
  have unit (t) : lorentz (w t) (w t) = -1 := by
    have hh := unit_arc hv hvx t t
    rw [sub_self,cosh_zero] at hh
    unfold w;linarith
  have future (t) : 0 < w t 0 := by
    have hh : lorentz (w t) x.val < 0 := by
      unfold w
      rw [lorentz_add,lorentz_scale,lorentz_scale,hvx,x.property.1]
      linarith [cosh_pos t]
    have hu := x.property.1
    have heq : 2 * w t 0 * x.val 0 * (-lorentz (w t) x.val) +
        (x.val 0)^2 * lorentz (w t) (w t) - (w t 0)^2 =
        (w t 0 * x.val 1 - x.val 0 * w t 1)^2 +
        (w t 0 * x.val 2 - x.val 0 * w t 2)^2 +
        (w t 0 * x.val 3 - x.val 0 * w t 3)^2 := by
      unfold lorentz at *
      linear_combination -(w t 0)^2 * hu
    rw [unit] at heq
    have hp : 0 < 2 * w t 0 * x.val 0 * (-lorentz (w t) x.val) := by
      linarith only [heq,sq_pos_of_pos x.property.2,sq_nonneg (w t 0),
        sq_nonneg (w t 0*x.val 1-x.val 0*w t 1),sq_nonneg (w t 0*x.val 2-x.val 0*w t 2),
        sq_nonneg (w t 0*x.val 3-x.val 0*w t 3)]
    have h2 := pos_of_mul_pos_left (pos_of_mul_pos_left hp (neg_pos.mpr hh).le) x.property.2.le
    linarith
  let γ (t : ℝ) : H := ⟨w t,unit t,future t⟩
  refine ⟨γ,Subtype.ext ?_,Subtype.ext ?_,?_,?_⟩
  · change w 0 = _
    simp [w]
  · change w D = _
    unfold w
    rw [he D,sub_self,sinh_zero,zero_div,zero_smul,zero_add,div_self (sinh_pos_aux hd).ne',one_smul]
  · intro t ht i
    change lorentz (w t) (n i) ≤ 0
    unfold w
    rw [he,lorentz_add,lorentz_scale,lorentz_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sinh_nn_aux (sub_nonneg.mpr ht.2)) (sinh_pos_aux hd).le) (hx i))
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sinh_nn_aux ht.1) (sinh_pos_aux hd).le) (hy i))
  · intro t s
    have eq : cosh (hypDist (γ t) (γ s)) = cosh |t-s| := by
      rw [(hyp_distance _ _).2,cosh_abs]
      exact unit_arc hv hvx _ _
    exact (invCosh_cosh (hyp_distance _ _).1).symm.trans
      ((congrArg invCosh eq).trans (invCosh_cosh (abs_nonneg _)))

end
end CFMP7.Descent.Rigidity

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Hyperbolic Real
noncomputable section

theorem model_geodesic (x y : Model) :
    ∃ γ : ℝ → Model, γ 0 = x ∧ γ (dist x y) = y ∧
      (∀ t ∈ Set.Icc 0 (dist x y), ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
        (γ t).pt.val = a • x.pt.val + b • y.pt.val) ∧
      ∀ t ∈ Set.Icc 0 (dist x y), ∀ s ∈ Set.Icc 0 (dist x y), dist (γ t) (γ s) = |t-s| := by
  by_cases ne : x = y
  · subst y
    refine ⟨fun _ => x,rfl,rfl,fun _ _ => ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩,?_⟩
    simp
  let D := dist x y
  have hd : 0 < D := dist_pos.mpr ne
  obtain ⟨v,hv,hvx,he⟩ := arc_form x.pt y.pt D hd (hyp_distance _ _).2
  let w (t : ℝ) := cosh t • x.pt.val+sinh t • v
  have unit (t) : lorentz (w t) (w t) = -1 := by
    have hh := unit_arc hv hvx t t
    rw [sub_self,cosh_zero] at hh
    unfold w;linarith
  have coeff (t : ℝ) (ht : t ∈ Set.Icc 0 D) :
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ w t = a • x.pt.val + b • y.pt.val := by
    let a := sinh (D-t)/sinh D
    let b := sinh t/sinh D
    have ha : 0 ≤ a := div_nonneg (sinh_nn_aux (sub_nonneg.mpr ht.2)) (sinh_pos_aux hd).le
    have hb : 0 ≤ b := div_nonneg (sinh_nn_aux ht.1) (sinh_pos_aux hd).le
    have eq : w t = a • x.pt.val + b • y.pt.val := he t
    refine ⟨a,b,ha,hb,?_,eq⟩
    have h := unit t
    rw [eq,lorentz_add,lorentz_scale,lorentz_scale,lorentz_swap x.pt.val (_+_),
      lorentz_swap y.pt.val (_+_),lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,
      lorentz_scale,lorentz_scale,lorentz_swap y.pt.val x.pt.val,x.pt.property.1,y.pt.property.1] at h
    have le := mul_le_mul_of_nonneg_left (product_one x.pt y.pt) (mul_nonneg ha hb)
    nlinarith
  have future (t : ℝ) (ht : t ∈ Set.Icc 0 D) : 0 < w t 0 := by
    obtain ⟨a,b,ha,hb,_,h⟩ := coeff t ht
    rw [h,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rcases ha.eq_or_lt with h'|h'
    · rcases hb.eq_or_lt with h''|h''
      · have hu := unit t
        rw [h,← h',← h''] at hu
        norm_num [lorentz] at hu
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha x.pt.property.2.le) (mul_pos h'' y.pt.property.2)
    exact add_pos_of_pos_of_nonneg (mul_pos h' x.pt.property.2) (mul_nonneg hb y.pt.property.2.le)
  let γ (t : ℝ) : Model :=
    if ht : t ∈ Set.Icc 0 D then ⟨⟨w t,unit t,future t ht⟩⟩ else x
  have val (t) (ht : t ∈ Set.Icc 0 D) : (γ t).pt.val = w t := by simp only [γ,dif_pos ht]
  have ext' (u v : Model) (h : u.pt.val = v.pt.val) : u = v :=
    congrArg Model.mk (Subtype.ext h)
  refine ⟨γ,ext' _ _ ?_,ext' _ _ ?_,?_,?_⟩
  · rw [val _ (Set.left_mem_Icc.mpr hd.le)]
    simp [w]
  · change (γ D).pt.val = _
    rw [val _ (Set.right_mem_Icc.mpr hd.le)]
    unfold w
    rw [he D,sub_self,sinh_zero,zero_div,zero_smul,zero_add,div_self (sinh_pos_aux hd).ne',one_smul]
  · intro t ht
    rw [val _ ht]
    exact coeff t ht
  · intro t ht s hs
    change invCosh (-lorentz (γ t).pt.val (γ s).pt.val) = _
    rw [val _ ht,val _ hs]
    unfold w
    rw [unit_arc hv hvx,← cosh_abs,invCosh_cosh (abs_nonneg _)]

end
end CFMP7.Descent.Rigidity
