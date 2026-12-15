import Lean_Code.Proofs.Sharp.Round
import Lean_Code.Foundations.Descent.AmbientProper
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Topological manifold charts on the marked fixed affine core.
They are homeomorphisms from actual open subsets of the quotient onto
Euclidean balls or half balls, with the truncation boundary mapped onto
the equatorial disk in the latter case. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Descent CFMP7.Descent.Rigidity CFMP7.Realization
open Set Filter Topology Real

abbrev R3 := Fin 3 → ℝ
def region (b : Prop) (r : ℝ) : Set R3 :=
  {v | (v 0)^2 + (v 1)^2 + (v 2)^2 < r^2 ∧ (b → 0 ≤ v 2)}

def LocalHalfSpace {X : Type} [TopologicalSpace X] (bd : Set X) (x : X) : Prop :=
  ∃ (U : Set X) (r : ℝ) (_ : IsOpen U) (hx : x ∈ U) (_ : 0 < r)
    (e : U ≃ₜ region (x ∈ bd) r),
       (e ⟨x,hx⟩).val = 0 ∧ ∀ z : U, z.val ∈ bd ↔ x ∈ bd ∧ (e z).val 2 = 0

private def spatial (v : V4) : R3 := fun i => v i.succ

private def time (w : R3) := √(1 + (w 0)^2 + (w 1)^2 + (w 2)^2)

private theorem time_pos (w : R3) : 0 < time w := by unfold time; positivity

private theorem time_sq (w : R3) : (time w)^2 = 1 + (w 0)^2 + (w 1)^2 + (w 2)^2 :=
  Real.sq_sqrt (by positivity)

private def spatialHomeo (b : Prop) (r : ℝ) : modelBall b r ≃ₜ region b (sinh r) where
  toFun x := ⟨spatial x.val,by
    obtain ⟨hu,hp,ha,hb⟩ := x.property
    unfold lorentz at hu
    refine ⟨?_,hb⟩
    change (x.val 1)^2 + (x.val 2)^2 + (x.val 3)^2 < (sinh r)^2
    nlinarith [cosh_sq_sub_sinh_sq r]⟩
  invFun v := ⟨![time v.val,v.val 0,v.val 1,v.val 2],by
    refine ⟨?_,time_pos _,?_,v.property.2⟩
    · change -(time v.val * time v.val) + v.val 0*v.val 0 + v.val 1*v.val 1 +
        v.val 2*v.val 2 = -1
      linarith [time_sq v.val]
    · change time v.val < cosh r
      nlinarith [v.property.1,time_sq v.val,cosh_sq_sub_sinh_sq r,cosh_pos r]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    fin_cases j
    · change time (spatial x.val) = x.val 0
      have h := x.property.1
      unfold lorentz at h
      have ht : (time (spatial x.val))^2 = 1 + (x.val 1)^2 + (x.val 2)^2 +
          (x.val 3)^2 := time_sq _
      nlinarith [time_pos (spatial x.val),x.property.2.1]
    all_goals rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun v : region b (sinh r) => time v.val)
      unfold time
      have h (i : Fin 3) : Continuous (fun v : region b (sinh r) => v.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact (((continuous_const.add ((h 0).pow 2)).add ((h 1).pow 2)).add ((h 2).pow 2)).sqrt
    · exact (continuous_apply 0).comp continuous_subtype_val
    · exact (continuous_apply 1).comp continuous_subtype_val
    · exact (continuous_apply 2).comp continuous_subtype_val

private theorem from_patch {X : Type} [TopologicalSpace X] (bd : Set X)
    (p : Patch X) (hm : p.Models bd) : LocalHalfSpace bd p.center := by
  obtain ⟨r,φ,hr,h0,hb,hbdy,hd⟩ := hm
  let E := hb.equiv φ
  let embed (z : modelBall (p.center ∈ bd) r) : Model :=
    ⟨⟨z.val,z.property.1,z.property.2.1⟩⟩
  have ce : Continuous embed := identifyH_continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have he (u v : p.U) : dist (embed (E u)) (embed (E v)) = p.d u.val v.val := by
    apply cosh_injOn dist_nonneg (p.nonneg _ u.property _ v.property)
    exact (hyp_distance _ _).2.trans (hd _ u.property _ v.property).symm
  have cf : Continuous (embed ∘ E) := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
        (p.small x.val x.property ε hε)] with y hy
    rw [dist_comm,Function.comp_apply,Function.comp_apply,he]
    exact hy.2
  have cf' : Continuous E := by
    exact (continuous_subtype_val.comp (model_inverse.comp cf)).subtype_mk _
  have ci : Continuous E.symm := by
    suffices Continuous (fun z => (E.symm z).val) from this.subtype_mk _
    refine continuous_iff_continuousAt.mpr fun z S hS => ?_
    obtain ⟨ε,hε,H⟩ := p.base _ (E.symm z).property _ hS
    change {y | (E.symm y).val ∈ S} ∈ 𝓝 z
    filter_upwards [ce.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (embed z) hε)] with y hy
    apply H _ (E.symm y).property
    rw [← he,E.apply_symm_apply,E.apply_symm_apply,dist_comm]
    exact hy
  let e : p.U ≃ₜ modelBall (p.center ∈ bd) r := ⟨E,cf',ci⟩
  have ho : IsOpen p.U := isOpen_iff_mem_nhds.mpr fun x hx =>
    mem_of_superset (p.small _ hx 1 zero_lt_one) fun _ hh => hh.1
  refine ⟨p.U,sinh r,ho,p.inside,sinh_pos_iff.mpr hr,e.trans (spatialHomeo _ r),?_,
    fun z => hbdy _ z.property⟩
  change spatial (φ p.center) = 0
  rw [h0]
  funext i
  fin_cases i <;> rfl

private theorem transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {bd : Set X} {bd' : Set Y} (hb : ∀ x, e x ∈ bd' ↔ x ∈ bd)
    {x : X} (h : LocalHalfSpace bd' (e x)) : LocalHalfSpace bd x := by
  obtain ⟨U,r,ho,hx,hr,f,h0,hf⟩ := h
  let k : (e ⁻¹' U) ≃ₜ U := e.subtype (fun _ => Iff.rfl)
  have he : (e x ∈ bd') = (x ∈ bd) := propext (hb x)
  revert f
  rw [he]
  intro f h0 hf
  exact ⟨e ⁻¹' U,r,ho.preimage e.continuous,hx,hr,k.trans f,h0,
    fun z => (hb z.val).symm.trans (hf (k z))⟩

open CFMP7.Kernel

theorem fixed_charts {T : Type} [Fintype T] {P : Pairing T} (o : Orientable P)
    (hs : SeparateSix P) (h6 : ∀ e, 6 ≤ degree P e) (x : FixedCore P) :
    LocalHalfSpace (boundary (standard_compatible P)) x := by
  obtain ⟨A,c,ha,H⟩ := round_at o hs h6 x
  obtain ⟨p,hp,hm,_⟩ := H.patch ha
  have hh := from_patch _ p hm
  rw [hp] at hh
  refine transport (fixedCoreHomeomorph c).symm ?_ hh
  intro y
  obtain ⟨⟨t,z⟩,rfl⟩ := Quot.exists_rep y
  change point c t (blockHomeomorph standard (A t) z) ∈ boundary c ↔
    point (standard_compatible P) t z ∈ boundary (standard_compatible P)
  rw [point_boundary,point_boundary]
  exact exists_congr fun _ => change_cut_iff (A t) z.property

open TopologicalSpace

theorem second_countable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {bd : Set X} (h : ∀ x, LocalHalfSpace bd x) : SecondCountableTopology X := by
  choose U r ho hx hr e _ _ using h
  have hc : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  letI (i : s) : SecondCountableTopology (U i.val) :=
    (e i.val).isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=fun i : s => U i.val)
    (fun i => ho _) (eq_univ_of_forall fun x => ?_)
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩

end CFMPA.Sharp

namespace CFMPA.Sharp
open CFMP7.Spec CFMP7.Descent Metric Filter Topology
theorem from_local_chart {X : Type} [MetricSpace X] {bd : Set X} {x : X}
    (h : LocalChart bd x) : LocalHalfSpace bd x := by
  obtain ⟨r,φ,hr,h0,hb,hbdy,hd⟩ := h
  let p : Patch X := {
    U := ball x r
    d := dist
    center := x
    r := r/2
    pos := by positivity
    inside := mem_ball_self hr
    nonneg := fun _ _ _ _ => dist_nonneg
    sep := fun _ _ _ _ => dist_eq_zero
    symm := fun y _ z _ => dist_comm y z
    tri := fun y _ z _ t _ => dist_triangle y z t
    small := by
      intro y hy ε hε
      filter_upwards [isOpen_ball.mem_nhds hy,ball_mem_nhds y hε] with z hz h
      exact ⟨hz,by rw [dist_comm]; exact h⟩
    base := by
      intro y _ S hs
      obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
      exact ⟨ε,hε,fun z _ hz => he (by rwa [mem_ball,dist_comm])⟩
    shut := by
      have he : {y | y ∈ ball x r ∧ dist x y ≤ r/2} = closedBall x (r/2) := by
        ext y
        simp only [Set.mem_setOf,mem_ball,mem_closedBall,dist_comm x y]
        exact and_iff_right_of_imp fun h => by linarith
      rw [he];exact isClosed_closedBall }
  exact from_patch bd p ⟨r,φ,hr,h0,hb,hbdy,hd⟩
end CFMPA.Sharp
