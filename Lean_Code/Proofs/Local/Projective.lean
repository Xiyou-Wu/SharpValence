import Lean_Code.Foundations.Geometry.Seam
import Lean_Code.Foundations.Geometry.OrientationLine
import Lean_Code.Proofs.Tilt

/-! R2 Proposition prop:canonical, lines 2674–2690.
Both simplices are developed into one Minkowski space. The common face
barycentre supplies a single affine chart containing both closed simplices. -/
noncomputable section
namespace CFMPA.Tilt
open CFMP7 CFMP7.Realization CFMP7.Frame CFMP7.Spec
open CFMP7.Spec.Orientation Set Finset

abbrev Chart := Vec ≃ₗ[ℝ] V4
def simplex (F : Chart) : Set V4 := F '' stdSimplex ℝ Idx
def project (o x : V4) : V4 := (-lorentz x o)⁻¹ • x

private theorem mid_neg (A : Realization.Gram) (i j : Idx) :
    row A (midpoint i) j < 0 := by
  obtain ⟨hs,hp,_⟩ := midpoint_regular i
  have hh : row A (midpoint i) j ≤
      ∑ k, ((if k=j then 2 * midpoint i k else 0) - midpoint i k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : k = j
    · subst k
      rw [if_pos rfl,A.diag]
      linarith
    rw [if_neg h]
    linarith only [mul_le_mul_of_nonneg_left (A.off j k (Ne.symm h)).le (hp k).1]
  rw [Finset.sum_sub_distrib,hs,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at hh
  have hu : midpoint i j ≤ 1/3 := by unfold Orientation.midpoint; split <;> norm_num
  linarith only [hh,hu]

private theorem chart_positive {A : Realization.Gram} {F : Chart}
    (hF : ∀ x y, lorentz (F x) (F y) = form A x y)
    (i : Idx) {x : V4} (hx : x ∈ simplex F) :
    0 < -lorentz x (F (midpoint i)) := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [hF,neg_pos]
  obtain ⟨k,hk⟩ : ∃ k, 0 < z k := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [hz.2] at hh
    norm_num at hh
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hz.1 j) (mid_neg A i j).le)
    ⟨k,Finset.mem_univ _,mul_neg_of_pos_of_neg hk (mid_neg _ _ _)⟩

private theorem one_scale (F : Chart) {x y : V4} (hx : x ∈ simplex F) (hy : y ∈ simplex F)
    {c : ℝ} (he : x = c • y) : c = 1 := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [← map_smul] at he
  have hs := hu.2
  rw [F.injective he] at hs
  simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv.2,mul_one] using hs

private theorem cross_scale (F G : Chart) (σ : Equiv.Perm Idx) (i : Idx)
    (hm : ∀ u : Vec, u i = 0 → G (move σ u) = F u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ z, a * F.symm z i = -b * G.symm z (σ i))
    {x y : V4} (hx : x ∈ simplex F) (hy : y ∈ simplex G)
    {c : ℝ} (hc : 0 < c) (he : x = c • y) : c = 1 := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hh := hs (F u)
  rw [F.symm_apply_apply,he,map_smul,G.symm_apply_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
    (mul_nonneg hc.le (hv.1 (σ i)))
  have hz : u i = 0 := le_antisymm (nonpos_of_mul_nonpos_right (hh.trans_le hneg) ha) (hu.1 i)
  apply one_scale G _ ⟨v,hv,rfl⟩ he
  refine ⟨move σ u, ⟨fun j => hu.1 _,?_⟩,hm u hz⟩
  rw [← Equiv.sum_comp σ]
  simp only [move_at,hu.2]

theorem projective_pair {A B : Realization.Gram} {F G : Chart} (σ : Equiv.Perm Idx) (i : Idx)
    (hF : ∀ x y, lorentz (F x) (F y) = form A x y)
    (hG : ∀ x y, lorentz (G x) (G y) = form B x y)
    (hm : ∀ u : Vec, u i = 0 → G (move σ u) = F u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ z, a * F.symm z i = -b * G.symm z (σ i)) :
    let U := simplex F ∪ simplex G
    let o := F (midpoint i)
    (∀ x ∈ U, 0 < -lorentz x o) ∧ Set.InjOn (project o) U := by
  have hp (x) (hx : x ∈ simplex F ∪ simplex G) : 0 < -lorentz x (F (midpoint i)) := by
    rcases hx with hx | hx
    · exact chart_positive hF i hx
    · rw [← hm _ (by simp [Orientation.midpoint] : midpoint i i = 0),move_midpoint]
      exact chart_positive hG (σ i) hx
  refine ⟨hp,?_⟩
  intro x hx y hy he
  let o := F (midpoint i)
  have hxy {x y : V4} (hx : x ∈ simplex F ∪ simplex G) (hy : y ∈ simplex F ∪ simplex G)
      (he : project o x = project o y) :
      ∃ c : ℝ, 0 < c ∧ x = c • y := by
    have h₁ := hp _ hx
    have h₂ := hp _ hy
    refine ⟨(-lorentz x o) * (-lorentz y o)⁻¹, mul_pos h₁ (inv_pos.mpr h₂),?_⟩
    rw [← smul_smul]
    change x = (-lorentz x o) • project o y
    rw [← he,project,smul_inv_smul₀ h₁.ne']
  have hfg {x y : V4} (hx : x ∈ simplex F) (hy : y ∈ simplex G)
      (he : project o x = project o y) : x = y := by
    obtain ⟨c,hc,he⟩ := hxy (Or.inl hx) (Or.inr hy) he
    rw [cross_scale F G σ i hm ha hb hs hx hy hc he,one_smul] at he
    exact he
  obtain ⟨c,_,he'⟩ := hxy hx hy he
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rwa [one_scale F hx hy he',one_smul] at he'
  · exact hfg hx hy he
  · exact (hfg hy hx he.symm).symm
  · rwa [one_scale G hx hy he',one_smul] at he'

end CFMPA.Tilt
