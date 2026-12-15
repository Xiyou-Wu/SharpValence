import Lean_Code.Foundations.Descent.BoundaryMap
import Lean_Code.Foundations.Descent.BoundaryRigid

/-! R1 §7. The open analytic step can be localized exactly to
cross-ratio preservation. The reverse implication from the original
BKM obligation checks that this target is no stronger than BKM. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

/-- Only the cross-ratio equations are missing after constructing
the boundary bijection of a bilipschitz deck map. -/
def CrossRigidity : Prop :=
  ∀ (d : H → H → ℝ) (K : Set H), Distance d → Domain K → NullAtInfinity K →
    ∀ (f : H → H) (L : ℝ), f '' K = K → 1 ≤ L → LipschitzBounds d K f L →
    ∀ (e : ideal K ≃ ideal K), ExtendsTo K f e →
      CrossRatios (distortion (fun x : ideal K => x.val) (fun x => (e x).val))

theorem boundary_of_cross (rig : CrossRigidity) : Assembly.BoundaryRigidity := by
  intro d K hd hk null f L onto hL hb I n m hn hm inc planes
  obtain ⟨e,he,h⟩ := boundary_map hd hk.convex onto hL hb
  exact ⟨e,fun i => h _ _ (hn i) (hm i) (inc i) (planes i),rig d K hd hk null f L onto hL hb e he⟩

variable {d : H → H → ℝ} {K : Set H} {f : H → H} {e : ideal K ≃ ideal K}

private theorem close_ideal (hd : Distance d) {x y : ℕ → H} {B : ℝ}
    (h : ∀ i, d (x i) (y i) ≤ B) {u : Space}
    (hu : sqNorm u = 1) (hy : Tendsto (klein ∘ y) atTop (𝓝 u)) :
    Tendsto (klein ∘ x) atTop (𝓝 u) := by
  have hc : Continuous sqNorm := by unfold sqNorm; fun_prop
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ((hc.tendsto u).comp hy)
  rw [hu,sub_self] at hl
  have he : Tendsto (fun i => 1/(y i).val 0) atTop (𝓝 0) := by
    have hh := hl.sqrt
    rw [Real.sqrt_zero] at hh
    refine hh.congr fun i => ?_
    simp only [Function.comp_apply,norm_klein,sub_sub_cancel]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (y i).property.2.le]
  have bd (i) : dist (klein (x i)) (klein (y i)) ≤
      Real.sqrt (2*(Real.cosh B-1)*(1/(y i).val 0)) := by
    have hw := klein_lower hd (x i) (y i)
    have hm : Real.cosh (d (x i) (y i)) ≤ Real.cosh B := by
      have hp := (hd (x i) (y i)).1
      exact le_of_not_gt fun h' => (h i).not_gt ((cosh_lt (hp.trans (h i)) hp).mp h')
    apply Real.le_sqrt_of_sq_le
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (y i).property.2]
    have h' := mul_le_mul_of_nonneg_left (ht_one (x i))
      (mul_nonneg (sq_nonneg (dist (klein (x i)) (klein (y i)))) (y i).property.2.le)
    linarith
  have zero := (he.const_mul (2*(Real.cosh B-1))).sqrt
  rw [mul_zero,Real.sqrt_zero] at zero
  have hdist : Tendsto (fun i => dist (klein (x i)) (klein (y i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds zero (fun _ => dist_nonneg) bd
  exact (tendsto_iff_dist_tendsto_zero.mpr (by
    have hh := hdist.add (tendsto_iff_dist_tendsto_zero.mp hy)
    rw [add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun i => dist_triangle _ (klein (y i)) _)))

theorem cross_of_approx (hd : Distance d) (ha : Approximation d K f)
    (he : ExtendsTo K f e) :
    CrossRatios (distortion (fun x : ideal K => x.val) (fun x => (e x).val)) := by
  obtain ⟨G,iso,_,B,hB⟩ := ha
  obtain ⟨A,hA,hlin⟩ := linear_extension hd G iso
  have hc : Continuous light := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  have hL : Continuous A := A.continuous_of_finiteDimensional
  have repr (x : H) : light (klein x) = (x.val 0)⁻¹ • x.val := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (inv_mul_cancel₀ x.property.2.ne').symm
    · fin_cases i <;> first | exact div_eq_inv_mul (x.val 1) (x.val 0) | exact div_eq_inv_mul (x.val 2) (x.val 0) | exact div_eq_inv_mul (x.val 3) (x.val 0)
  have law (x : H) : A (light (klein x)) =
      A (light (klein x)) 0 • light (klein (G x)) := by
    rw [repr,repr,map_smul,← hlin,Pi.smul_apply,smul_eq_mul,smul_smul,mul_assoc,
      mul_inv_cancel₀ (G x).property.2.ne',mul_one]
  let r (u : ideal K) := A (light u.val) 0
  have map (u : ideal K) : A (light u.val) = r u • light (e u).val := by
    obtain ⟨z,hz,h⟩ := approx_ideal u.property
    have hg : Tendsto (klein ∘ G ∘ z) atTop (𝓝 (e u).val) :=
      close_ideal hd (fun i => hB (z i) (hz i)) (e u).property.2 (he u z hz h)
    have h1 := (hL.tendsto _).comp ((hc.tendsto _).comp h)
    have h2 := ((continuous_apply 0).tendsto _).comp h1
    have h3 := h2.smul ((hc.tendsto _).comp hg)
    exact tendsto_nhds_unique h1 (h3.congr fun i => (law (z i)).symm)
  have ratio (i j : ideal K) (hij : i ≠ j) :
      distortion (fun x : ideal K => x.val) (fun x => (e x).val) i j = r i * r j := by
    have neg := light_strict (e i).property.2 (e j).property.2
      (fun h => hij (e.injective (Subtype.ext h)))
    apply (div_eq_iff neg.ne).mpr
    rw [← hA,map,map,lorentz_scale,lorentz_swap _ (_ • _),lorentz_scale,
      lorentz_swap (light (e j).val),mul_assoc]
  intro i j k l ij ik il jk jl kl
  rw [ratio i j ij,ratio k l kl,ratio i k ik,ratio j l jl]
  ring

theorem cross_of_bkm (rig : BKM) : CrossRigidity := by
  intro d K hd hk null f L onto hL hb e he
  have self (x : H) (_ : x ∈ K) : d x x = 0 := by
    have hh := (hd x x).2
    rw [x.property.1,neg_neg] at hh
    have hp := (hd x x).1
    refine le_antisymm (le_of_not_gt fun h => ?_) hp
    have hl := (cosh_lt le_rfl hp).mpr h
    rw [hh,Real.cosh_zero] at hl
    exact lt_irrefl _ hl
  exact cross_of_approx hd (rig d K hd hk null f (quasi_of_bilipschitz self onto hL hb)) he

end
end CFMP7.Descent.Rigidity
