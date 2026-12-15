import Lean_Code.Foundations.Geometry.TopOrientRecovery

/-! Orient an open neighbourhood without imposing any relation to orientations
away from the neighbourhood. All sign comparisons use genuine charts into
this same open set. -/
noncomputable section
namespace CFMPA.Review.Germs
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Set Topology Equiv
open scoped Classical
variable {X : Type} [TopologicalSpace X] {U : Set X}

def clip (z : U) (x : X) : U := if h : x ∈ U then ⟨x,h⟩ else z

omit [TopologicalSpace X] in
theorem clip_val (z : U) {x : X} (hx : x ∈ U) : (clip z x).val = x := by simp [clip,hx]

theorem chart_clip (z : U) {f : Model → X} {d : Set Model}
    (h : Chart f d) (sub : MapsTo f d U) : Chart (clip z ∘ f) d := by
  refine ⟨h.opened,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    exact (continuousOn_iff_continuous_restrict.mp h.cont).congr
      (fun x => (clip_val z (sub x.property)).symm)
  · intro a ha b hb eq
    exact h.inj ha hb ((clip_val z (sub ha)).symm.trans
      ((congrArg Subtype.val eq).trans (clip_val z (sub hb))))
  · intro region op sub'
    have eq : (clip z ∘ f) '' region = (Subtype.val : U → X) ⁻¹' (f '' region) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(clip_val z (sub (sub' hx))).symm⟩
      · rintro ⟨x,hx,e⟩
        exact ⟨x,hx,Subtype.ext ((clip_val z (sub (sub' hx))).trans e)⟩
    rw [eq]
    exact (h.maps_open _ op sub').preimage continuous_subtype_val

theorem near_connected (x : Model) (r : ℝ) :
    IsPreconnected (inside ∩ Metric.ball x r) := by
  have E : IsInducing (Subtype.val : Model → Vec) := ⟨rfl⟩
  apply E.isPreconnected_image.mp
  suffices H : Convex ℝ (Subtype.val '' (inside ∩ Metric.ball x r)) from H.isPreconnected
  rintro _ ⟨p,⟨hp,bp⟩,rfl⟩ _ ⟨q,⟨hq,bq⟩,rfl⟩ a b ha hb hsum
  have total : mass (a • p.val + b • q.val) = 1 := by
    have h := p.property
    have k := q.property
    unfold mass at *
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      h,k,mul_one,hsum]
  refine ⟨⟨_,total⟩,⟨fun i => ?_, (convex_ball x.val r)
    (show p.val ∈ Metric.ball x.val r from bp) (show q.val ∈ Metric.ball x.val r from bq)
    ha hb hsum⟩, rfl⟩
  change a * p.val i + b * q.val i ∈ Ioo (0:ℝ) (2/3)
  exact convex_Ioo (𝕜 := ℝ) _ _ (hp i) (hq i) ha hb hsum

variable {T : Type} (P : Pairing T) {W : Set (FixedCore P)} (z : W) (O : Orientation W)

def LocalSign (t : T) (x : Model) (u : ℤˣ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    (∀ y ∈ Metric.ball x r, Block standard y.val → proj P t y ∈ W) ∧
    ∀ y ∈ inside ∩ Metric.ball x r, O.sign (clip z ∘ proj P t) y = u

theorem pick_sign (op : IsOpen W) (t : T) (x : Model) (hx : Block standard x.val)
    (mem : proj P t x ∈ W) : ∃ u, LocalSign P z O t x u := by
  let d : Set Model := {y | Block standard y.val}
  have H := proj_cont P t (domain := d) (fun _ h => h)
  obtain ⟨r,hr,B⟩ := Metric.mem_nhdsWithin_iff.mp
    ((H x (show x ∈ d from hx)).preimage_mem_nhdsWithin (op.mem_nhds mem))
  have sub : MapsTo (proj P t) (inside ∩ Metric.ball x r) W :=
    fun _ h => B ⟨h.2,inside_block h.1⟩
  have chart := chart_clip z ((inside_chart P t).restrict
    (inside_open.inter Metric.isOpen_ball) inter_subset_left) sub
  by_cases ne : (inside ∩ Metric.ball x r).Nonempty
  · obtain ⟨y,hy⟩ := ne
    exact ⟨_,r,hr,fun _ h h' => B ⟨h,h'⟩,fun _ hy' =>
      O.component chart (Subset.refl _) (near_connected x r) hy' hy⟩
  · exact ⟨1,r,hr,fun _ h h' => B ⟨h,h'⟩,fun y hy => (ne ⟨y,hy⟩).elim⟩

theorem approach {x : Model} (hx : Block standard x.val)
    (hu : ∀ i, x.val i < 2/3) (i : Idx) (hz : x.val i = 0)
    {d : Set Model} (op : IsOpen d) (mem : x ∈ d) :
    ∃ p ∈ d, p.val ∈ Spec.Orientation.regular ∧ p.val i = 0 := by
  let y := Spec.Orientation.midpoint i
  have hy : y ∈ Spec.Orientation.regular := Spec.Orientation.midpoint_regular i
  obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp op
  have hxV : x.val ∈ V := by rwa [← e] at mem
  have hcl : x.val ∈ closure (openSegment ℝ x.val y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x.val y)
  obtain ⟨_,hv,a,b,ha,hb,sum,rfl⟩ := (mem_closure_iff.mp hcl V hV hxV)
  have total : mass (a • x.val + b • y) = 1 := by
    simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.total,hy.1,mul_one,sum]
  refine ⟨⟨_,total⟩,by rw [← e]; exact hv,⟨total,fun j => ?_,fun j k ne => ?_⟩,?_⟩
  · change a * x.val j + b * y j ∈ Ico (0:ℝ) (2/3)
    exact convex_Ico (𝕜 := ℝ) _ _ ⟨hx.nonneg j,hu j⟩ (hy.2.1 j) ha.le hb.le sum
  · dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_pos hb (hy.2.2 j k ne),mul_nonneg ha.le (add_nonneg (hx.nonneg j) (hx.nonneg k))]
  · simp [hz,y,Spec.Orientation.midpoint]

end CFMPA.Review.Germs
