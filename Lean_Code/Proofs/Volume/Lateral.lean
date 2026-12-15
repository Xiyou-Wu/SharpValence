import Lean_Code.Proofs.Volume.EdgeTerm
import Lean_Code.Proofs.Volume.Minor

/-! Exact affine coordinate parameterization of the surviving finite edge.
Two distinct lateral normals leave precisely two nonzero coordinates. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Cell CFMP7.Realization Set MeasureTheory Real CFMPA.Hessian
open CFMPA.Volume (edgeQ edge_exact)

def edgeVec (k l : Idx) (u : ℝ) : Vec := Pi.single k u + Pi.single l (1-u)

def edgeParam (k l : Idx) (u : ℝ) : Param := fun r => edgeVec k l u r.succ

theorem edge_sum (k l : Idx) (u : ℝ) : ∑ i, edgeVec k l u i = 1 := by
  simp [edgeVec,Pi.single_apply,Finset.sum_add_distrib]

theorem edge_point (k l : Idx) (u : ℝ) : point (edgeParam k l u) = edgeVec k l u := by
  obtain ⟨p,hp⟩ := point_onto (edge_sum k l u)
  have he : edgeParam k l u = p := by
    funext r
    rw [edgeParam,← hp]
    fin_cases r <;> rfl
  rw [he,hp]

theorem edge_row (A : Realization.Gram) (k l : Idx) (u : ℝ) (i : Idx) :
    row A (edgeVec k l u) i = u*A.g i k+(1-u)*A.g i l := by
  simp [row,edgeVec,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib]

theorem edge_q {A : Realization.Gram} {k l : Idx} {a : ℝ} (ha : A.g k l = -a) (u : ℝ) :
    q A (edgeParam k l u) = edgeQ a u := by
  rw [q,edge_point,form]
  have h (f : Vec) : (∑ i, edgeVec k l u i * f i) = u*f k+(1-u)*f l := by
    simp [edgeVec,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib]
  rw [h,edge_row,edge_row,A.diag,A.diag,A.symm l k,ha,edgeQ]
  ring

theorem edge_mem {A : Realization.Gram} {k l : Idx} {a : ℝ} (ha : A.g k l = -a)
    (hp : 1 < a) (u : ℝ) :
    edgeParam k l u ∈ region A ↔ u ∈ Icc (1/(1+a)) (a/(1+a)) := by
  change Block A (point (edgeParam k l u)) ↔ _
  rw [edge_point]
  have h₀ : 0 < 1+a := by linarith
  constructor
  · intro h
    have hl := h.cut l
    have hk := h.cut k
    rw [edge_row,A.symm l k,ha,A.diag] at hl
    rw [edge_row,A.diag,ha] at hk
    rw [mem_Icc,div_le_iff₀ h₀,le_div_iff₀ h₀]
    constructor <;> linarith
  · intro h
    have hu := (div_le_iff₀ h₀).mp h.1
    have hv := (le_div_iff₀ h₀).mp h.2
    have up : 0 ≤ u := (by positivity : 0 ≤ 1/(1+a)).trans h.1
    have vp : 0 ≤ 1-u := sub_nonneg.mpr (h.2.trans ((div_le_iff₀ h₀).mpr (by linarith)))
    refine ⟨?_,edge_sum _ _ _,?_⟩
    · intro i
      simp only [edgeVec,Pi.add_apply,Pi.single_apply]
      split_ifs <;> positivity
    intro i
    rw [edge_row]
    by_cases h₁ : i = k
    · rw [h₁,A.diag,ha]; linarith
    by_cases h₂ : i = l
    · rw [h₂,A.diag,A.symm l k,ha]; linarith
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos up (by linarith [A.off i k h₁]))
      (mul_nonpos_of_nonneg_of_nonpos vp (by linarith [A.off i l h₂]))

set_option maxHeartbeats 1000000 in
theorem lateral_pair (A : Realization.Gram) (i j : Idx) (hne : i ≠ j) :
    ∃ (r : Fin 3) (l : Idx), r.succ ≠ l ∧ i ≠ r.succ ∧ i ≠ l ∧ j ≠ r.succ ∧ j ≠ l ∧
      Glue.index r.succ l = oppSlot i j ∧
      |cross (normal A (.inl i)) (normal A (.inl j)) r| = 1 := by
  fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
  · refine ⟨2,2,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(1:ℝ)| = 1
    norm_num
  · refine ⟨2,1,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(-1:ℝ)| = 1
    norm_num
  · refine ⟨1,1,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
  · refine ⟨2,2,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(-1:ℝ)| = 1
    norm_num
  · refine ⟨2,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(1:ℝ)| = 1
    norm_num
  · refine ⟨1,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
  · refine ⟨2,1,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(1:ℝ)| = 1
    norm_num
  · refine ⟨2,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
    change |(-1:ℝ)| = 1
    norm_num
  · refine ⟨0,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
  · refine ⟨1,1,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
  · refine ⟨1,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]
  · refine ⟨0,0,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    norm_num [cross,grad,normal,Pi.single_apply,Fin.succ]

theorem edgeTerm_exact (x : Six) (hx : x ∈ domain) (k : Wall → Fin 3)
    (hk : ∀ w, grad (normal (shape x hx.1) w) (k w) ≠ 0) (i j : Fin 4) (hne : i ≠ j) :
    let H := dualGram x
    √(discr x) * √(H i i*H j j - H i j ^ 2) *
      edgeTerm (shape x hx.1) k (.inl i) (.inl j) = x (oppSlot i j) := by
  let A := shape x hx.1
  let a := cosh (x (oppSlot i j))
  obtain ⟨r,l,h₀,h₁,h₂,h₃,h₄,he,hc⟩ := lateral_pair A i j hne
  have ha : A.g r.succ l = -a := by simp [A,shape,h₀,he,a]
  have hp : 1 < a := Real.one_lt_cosh.mpr (hx.1 _).ne'
  have hg : edgeChart (normal A (.inl i)) (normal A (.inl j)) r (edgeParam r.succ l) := by
    refine ⟨abs_ne_zero.mp (by rw [hc]; norm_num),fun u => ⟨?_,?_,?_⟩⟩
    · simp [edgeParam,edgeVec,h₀]
    · simp [edge_point,edgeVec,h₁,h₂]
    · simp [edge_point,edgeVec,h₃,h₄]
  have hv : (.inl j : Wall) ∈ neighbors (.inl i) := neighbor_iff.mpr hne
  have hbound : 1/(1+a) ≤ a/(1+a) := div_le_div_of_nonneg_right hp.le (by linarith)
  have hm := measurableSet_Icc (a:=1/(1+a)) (b:=a/(1+a))
  have hI : edgeTerm A k (.inl i) (.inl j) =
      (∫ u in (1/(1+a))..(a/(1+a)), 1/edgeQ a u) := by
    rw [edgeTerm_chart (hk _) hv hg,hc,div_one,intervalIntegral.integral_of_le hbound,
      ← integral_Icc_eq_integral_Ioc,← integral_indicator hm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      simp only [Set.indicator,edge_mem (A:=shape x hx.1) ha hp,edge_q (A:=shape x hx.1) ha]
  dsimp only
  rw [hI]
  exact edge_exact x hx i j hne

end CFMPA.Density.Flux
