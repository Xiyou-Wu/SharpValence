import Lean_Code.Proofs.Global.Change
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation on the fixed central domain, before adding boundary
velocities. Compactness supplies a single parameter interval. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization Set Filter Topology MeasureTheory Real

theorem fixed_integral {K : Set Param} (hk : IsCompact K)
    (f : ℝ → Param → ℝ) (g : Param → ℝ) (t : ℝ)
    (hs : ∀ p ∈ K, ContDiffAt ℝ 1 (Function.uncurry f) (t,p))
    (hd : ∀ p ∈ K, HasDerivAt (fun z => f z p) (g p) t) :
    HasDerivAt (fun z => ∫ p in K, f z p) (∫ p in K, g p) t := by
  let U := {a | ContDiffAt ℝ 1 (Function.uncurry f) a}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun x h => (show ContDiffAt ℝ 1 (Function.uncurry f) x from h).eventually (by norm_num)
  obtain ⟨V,W,hv,_,ht,hw,hvw⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t)) hk hu (by
      rintro ⟨a,p⟩ ⟨ha,hp⟩
      change a = t at ha
      subst a
      exact hs p hp)
  obtain ⟨J,hj,hjt,hjv⟩ := exists_compact_subset hv (ht (mem_singleton t))
  have hmem : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp hjt
  have htj := mem_of_mem_nhds hmem
  let D := fun z p => fderiv ℝ (Function.uncurry f) (z,p) (1,0)
  have he (z) (hz : z ∈ J) (p) (hp : p ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry f) (z,p) := hvw ⟨hjv hz,hw hp⟩
  have hD (z) (hz : z ∈ J) (p) (hp : p ∈ K) :
      HasDerivAt (fun s => f s p) (D z p) z :=
    ((he z hz p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z p)) rfl
  have hc : ContinuousOn (Function.uncurry D) (J ×ˢ K) := by
    rintro ⟨z,p⟩ ⟨hz,hp⟩
    exact (((he z hz p hp).continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := ((1:ℝ),(0:Param))))).continuousWithinAt
  obtain ⟨C,hC⟩ := (hj.prod hk).exists_bound_of_continuousOn hc
  have hi (z) (hz : z ∈ J) : IntegrableOn (f z) K := by
    refine ContinuousOn.integrableOn_compact hk ?_
    intro p hp
    exact ((he z hz p hp).continuousAt.comp
      (show ContinuousAt (fun y : Param => (z,y)) p by fun_prop)).continuousWithinAt
  have hi' : IntegrableOn (D t) K := by
    refine ContinuousOn.integrableOn_compact hk ?_
    exact hc.comp (f := fun y => (t,y)) (by fun_prop) (fun _ hy => ⟨htj,hy⟩)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict K) (F := f) (F' := D) (bound := fun _ => C) hmem
    (eventually_of_mem hmem (fun z hz => (hi z hz).aestronglyMeasurable)) (hi t htj)
    hi'.aestronglyMeasurable
    ((ae_restrict_mem hk.measurableSet).mono fun p hp z hz => hC (z,p) ⟨hz,hp⟩)
    (integrableOn_const hk.measure_lt_top.ne)
    ((ae_restrict_mem hk.measurableSet).mono fun p hp z hz => hD z hz p hp)).2
  rwa [show (∫ p in K, g p) = ∫ p in K, D t p from
    setIntegral_congr_fun hk.measurableSet (fun p hp => (hd p hp).unique (hD t htj p hp))]

theorem fixed_variation (A : Realization.Gram) (hA : Ordinary A) (B : ℝ → Mat) (b : Mat)
    (t : ℝ) (ha : B t = Matrix.of A.g)
    (hd : ∀ i j, HasDerivAt (fun z => B z i j) (b i j) t)
    (hc : ∀ i j, ContDiffAt ℝ 1 (fun z => B z i j) t) :
    HasDerivAt (fun z => ∫ p in region A, raw (B z) p)
      (∫ p in region A, ∑ i, fieldD A (velocity A b) p i) t := by
  apply fixed_integral (region_compact A) _ _ _ _ (fun p hp => density_deriv A hA B b t ha hd hp)
  intro p hp
  have hm (i j) : ContDiffAt ℝ 1 (fun a : ℝ × Param => B a.1 i j) (t,p) :=
    (hc i j).comp (t,p) contDiffAt_fst
  have he (i) : ContDiffAt ℝ 1 (fun a : ℝ × Param => point a.2 i) (t,p) := by
    fin_cases i <;> simp [point] <;> fun_prop
  have hd' : ContDiffAt ℝ 1 (fun a : ℝ × Param => -(B a.1).det) (t,p) := by
    simp only [Matrix.det_apply']
    apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.mul contDiffAt_const
    exact contDiffAt_prod fun i _ => hm _ _
  have hq : ContDiffAt ℝ 1 (fun a : ℝ × Param => -quad (B a.1) (point a.2)) (t,p) := by
    simp only [quad, Matrix.mulVec, dotProduct]
    exact (ContDiffAt.sum (fun i _ => (he i).mul
      (ContDiffAt.sum (fun j _ => (hm i j).mul (he j))))).neg
  have hpos : 0 < -(B t).det := by rw [ha,Frame.gram_det,neg_neg]; exact hA
  have hpq : 0 < -quad (B t) (point p) := by rw [ha,quad,← form_matrix]; exact q_pos A hp
  exact (hd'.sqrt hpos.ne').div (hq.pow 2) (sq_pos_of_pos hpq).ne'

end CFMPA.Density
