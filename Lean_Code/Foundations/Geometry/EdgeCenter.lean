import Lean_Code.Foundations.Geometry.EdgeMatch

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real
variable {A : Realization.Gram}

structure Axial (R : V4 ≃ₗ[ℝ] V4) : Prop where
  iso : ∀ u v, lorentz (R u) (R v) = lorentz u v
  fst : ∀ u, R u 1 = u 1
  snd : ∀ u, R u 2 = u 2

def axis (τ : Equiv.Perm Idx) (x : Vec) : Prop := x (τ 2) = 0 ∧ x (τ 3) = 0

theorem on_axis (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ)
    {x : Vec} (e : axis τ x) : radial h τ α x 1 = 0 ∧ radial h τ α x 2 = 0 := by
  obtain ⟨H,K⟩ := transverse h τ α x
  simp only [H,K,e.1,e.2,mul_zero,zero_mul,add_zero,and_self]

def reversed : V4 ≃ₗ[ℝ] V4 where
  toFun x := ![x 0,-x 1,-x 2,x 3]
  invFun x := ![x 0,-x 1,-x 2,x 3]
  left_inv x := by funext j; fin_cases j <;> simp
  right_inv x := by funext j; fin_cases j <;> simp
  map_add' x y := by funext j; fin_cases j <;> simp <;> ring
  map_smul' t x := by funext j; fin_cases j <;> simp

theorem axial_boost {u : V4} (h1 : u 1 = 0) (h2 : u 2 = 0)
    (hu : lorentz u u = -1) (hp : 0 < u 0) :
    ∃ R : V4 ≃ₗ[ℝ] V4, Axial R ∧ R u = pole := by
  let L := LinearEquiv.ofBijective (boost u) (boost_bijective u)
  have he : L u = pole := boost_center hu hp
  refine ⟨L.trans reversed,⟨?_,?_,?_⟩,?_⟩
  · intro x y
    have H : lorentz (L x) (L y) = lorentz x y := boost_inner u x y
    simp [reversed,lorentz] at H ⊢
    exact H
  · intro x
    change -(boost u x 1) = x 1
    simp only [boost,LinearMap.neg_apply,mirror,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,h1,show pole 1 = 0 from rfl]
    simp
  · intro x
    change -(boost u x 2) = x 2
    simp only [boost,LinearMap.neg_apply,mirror,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,h2,show pole 2 = 0 from rfl]
    simp
  · rw [LinearEquiv.trans_apply,he]
    funext j
    fin_cases j <;> simp [reversed,pole]

theorem center (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ)
    (x : Piece A) (hx : axis τ x.val) :
    ∃ R : V4 ≃ₗ[ℝ] V4, Axial R ∧
      R (radial h τ α (Realization.normalize A x.val)) = pole ∧
      ∀ i, row A x.val i = 0 → ∀ u, R (radial h τ α u) 3 = -row A u i := by
  let F := radial h τ α
  let y := Realization.normalize A x.val
  have hy : axis τ y := by simp [axis,y,Realization.normalize,scale,hx.1,hx.2]
  have hu : lorentz (F y) (F y) = -1 :=
    (radial_form h τ α _ _).trans (normalized_unit x.property)
  have hp : 0 < F y 0 := by
    let q := slots (reorder A τ)
    have hs := S_pos (slots_pos (reorder A τ) 0)
    have hy1 : 0 ≤ y (τ 1) := mul_nonneg (scale_pos x.property).le (x.property.nonneg _)
    have hn : 0 ≤ F y 0 := by
      change 0 ≤ (S q * y (τ 1) + (q 0*q 1+q 3)*y (τ 2) + (q 0*q 2+q 4)*y (τ 3)) / √(S q)
      rw [hy.1,hy.2,mul_zero,mul_zero,add_zero,add_zero]
      exact div_nonneg (mul_nonneg hs.le hy1) (sqrt_nonneg _)
    unfold lorentz at hu
    nlinarith only [hn,hu,sq_nonneg (F y 1),sq_nonneg (F y 2),sq_nonneg (F y 3)]
  obtain ⟨h1,h2⟩ := on_axis h τ α hy
  obtain ⟨R,H,hr⟩ := axial_boost h1 h2 hu hp
  let G := F.trans R
  have hG (u v : Vec) : lorentz (G u) (G v) = form A u v :=
    (H.iso _ _).trans (radial_form h τ α _ _)
  have hc : G y = pole := hr
  by_cases ht : ∃ i, row A x.val i = 0
  · obtain ⟨i,hi⟩ := ht
    let v := G (Pi.single i 1)
    have hv : lorentz v v = 1 := by
      rw [show v = G _ from rfl, hG]
      simp [form,row,Pi.single_apply,ite_mul,A.diag]
    have hz : v 0 = 0 := by
      have he := row_frame hG i y
      rw [hc, show G _ = v from rfl] at he
      simp [lorentz,pole,y,Realization.normalize,row_scale,hi] at he
      exact he
    have ha : axis τ (Pi.single i 1) := by
      have e : x.val i ≠ 0 := by intro e; linarith [x.property.strictRow i]
      have h2 : τ 2 ≠ i := fun hi => e (hi ▸ hx.1)
      have h3 : τ 3 ≠ i := fun hi => e (hi ▸ hx.2)
      simp [axis,h2,h3]
    obtain ⟨hz1,hz2⟩ := on_axis h τ α ha
    have hv1 : v 1 = 0 := (H.fst _).trans hz1
    have hv2 : v 2 = 0 := (H.snd _).trans hz2
    obtain ⟨hP,hS⟩ := align_south hv hz
    let M := LinearEquiv.ofBijective (mirror (v - south)) (mirror_equiv _)
    refine ⟨R.trans M,⟨fun u w => (mirror_inner _ _ _).trans (H.iso _ _),?_,?_⟩,?_,?_⟩
    · intro u
      change mirror (v-south) (R u) 1 = _
      simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,
        hv1,show south 1 = 0 from rfl,H.fst]
      simp
    · intro u
      change mirror (v-south) (R u) 2 = _
      simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,
        hv2,show south 2 = 0 from rfl,H.snd]
      simp
    · change M (G y) = _
      rw [hc]
      exact hP
    · intro j hj u
      have eq : i = j := by
        by_contra hn
        exact disjoint_cuts x.property hn hi hj
      subst j
      have he : lorentz (M v) (M (G u)) = row A u i :=
        (mirror_inner _ _ _).trans (row_frame hG _ _)
      change M (G u) 3 = _
      rw [show M v = south from hS] at he
      simp [lorentz,south] at he
      linarith only [he]
  · exact ⟨R,H,hr,fun i hi => (ht ⟨i,hi⟩).elim⟩

end CFMP7.Frame.Edge
