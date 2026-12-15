import Lean_Code.Proofs.Global.Packing
import Lean_Code.Proofs.Family.Weak
import Lean_Code.Proofs.Local.Cellular

/-! Given any two straightened pieces in the same wall region, restrict
their transition map to the positive part of the second piece. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology MeasureTheory Real
open CFMP7.Spec (V4 lorentz)
open scoped Classical
variable {I : Type} {n : I → V4}

def step (F : Vec →ₗ[ℝ] V4) (b : Tile n) (hb : Ordinary b.A) : Mat :=
  LinearMap.toMatrix' ((b.coord hb).toLinearMap.comp F)

theorem step_apply (F : Vec →ₗ[ℝ] V4) (b : Tile n) (hb : Ordinary b.A) (v : Vec) :
    b.F ((step F b hb).mulVec v) = F v := by
  rw [step,LinearMap.toMatrix'_mulVec]
  exact (b.basis hb).apply_symm_apply _

theorem step_unit {F : Vec →ₗ[ℝ] V4} (hi : Function.Injective F) (b : Tile n)
    (hb : Ordinary b.A) : IsUnit (step F b hb) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  exact hi ((step_apply F b hb v).symm.trans ((congrArg b.F h).trans (step_apply F b hb w)))

theorem step_match {A : Realization.Gram} {F : Vec →ₗ[ℝ] V4}
    (h : ∀ x y, lorentz (F x) (F y) = form A x y) (b : Tile n) (hb : Ordinary b.A) :
    Match A b.A (step F b hb) := by
  let M := step F b hb
  have he (v w : Vec) : v ⬝ᵥ (Matrix.of A.g).mulVec w =
      v ⬝ᵥ (M.transpose * Matrix.of b.A.g * M).mulVec w := by
    rw [← form_matrix,← h,← step_apply F b hb v,← step_apply F b hb w,
      b.gram,form_matrix,Matrix.mul_assoc,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v,Matrix.vecMul_transpose,← Matrix.mulVec_mulVec]
  ext i j
  simpa [dotProduct,Matrix.mulVec,Pi.single_apply,ite_mul,mul_ite] using
    he (Pi.single i 1) (Pi.single j 1)

def part (A B : Realization.Gram) (M : Mat) : Set Param :=
  {p | p ∈ region A ∧ 0 < mass M p ∧ chart M p ∈ region B ∧ ∀ i, 0 < point (chart M p) i}

theorem part_meas (A B : Realization.Gram) (M : Mat) : MeasurableSet (part A B M) := by
  have hs : Continuous (mass M) := Flux.total_cont M
  have hc : Measurable (chart M) := measurable_pi_lambda _ fun i =>
    (Flux.image_cont M i.succ).measurable.div hs.measurable
  simp only [part,Set.setOf_and,Set.setOf_forall]
  exact (region_compact A).measurableSet.inter
    ((isOpen_lt continuous_const hs).measurableSet.inter
      (((region_compact B).measurableSet.preimage hc).inter (MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (((continuous_apply i).comp point_cont).measurable.comp hc))))

theorem part_ray {A : Realization.Gram} (F : Vec →ₗ[ℝ] V4) (b : Tile n) (hb : Ordinary b.A)
    {p : Param} (hp : p ∈ part A b.A (step F b hb)) :
    ∃ v, (∀ i, 0 < v i) ∧ b.F v = F (point p) := by
  let M := step F b hb
  refine ⟨M.mulVec (point p),?_,step_apply F b hb _⟩
  have hm : 0 < mass M p := hp.2.1
  change ∀ i, 0 < image M p i
  rw [← chart_eq M p hm.ne']
  exact fun i => mul_pos hm (hp.2.2.2 i)

theorem step_pos {M : Mat} {p q : Param} {r : ℝ} (hr : 0 < r)
    (he : image M p = r • point q) : 0 < mass M p ∧ chart M p = q := by
  have hm : mass M p = r := by
    simp only [mass,total,he,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,point_total,mul_one]
  refine ⟨hm.symm ▸ hr,?_⟩
  funext i
  rw [chart,he,hm,Pi.smul_apply,smul_eq_mul,Oct.point_succ,mul_div_cancel_left₀ _ hr.ne']

theorem step_hit (hn : WallNormals n) (a b : Tile n) (hb : Ordinary b.A)
    (x : Piece a.A) (z : Piece b.A) (hz : ∀ i, 0 < z.val i)
    (h : a.point hn x = b.point hn z) {q : Param} (hq : point q = z.val) :
    q ∈ chart (step a.F b hb) '' part a.A b.A (step a.F b hb) := by
  obtain ⟨p,hp⟩ := Flux.point_onto x.property.total
  let d := (√(-form a.A x.val x.val))⁻¹
  let e := (√(-form b.A z.val z.val))⁻¹
  have hd : 0 < d := Frame.scale_pos x.property
  have he : 0 < e := Frame.scale_pos z.property
  have h0 : a.F (d • x.val) = b.F (e • z.val) := congrArg Subtype.val h
  have hm : image (step a.F b hb) p = (e/d) • point q := by
    apply b.injective hb
    rw [image,step_apply,hp,hq,div_eq_inv_mul,← smul_smul, map_smul b.F,← h0,
      map_smul,inv_smul_smul₀ hd.ne']
  obtain ⟨hpos,hchart⟩ := step_pos (div_pos he hd) hm
  refine ⟨p,⟨?_,hpos,?_,?_⟩,hchart⟩
  · change Block a.A (point p)
    rw [hp]
    exact x.property
  · rw [hchart]
    change Block b.A (point q)
    rw [hq]
    exact z.property
  · rwa [hchart,hq]

end CFMPA.Density.Transport
