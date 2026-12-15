import Lean_Code.Interfaces.Measure

/-! No overlap mass in the gluing. The image of all lateral and all
truncating faces is a compact null set in the quotient. -/
noncomputable section
namespace CFMPA.Review.Volume
open CFMPA.Density CFMP7 CFMP7.Realization Set MeasureTheory Topology
open scoped Classical ENNReal
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

private theorem plane_null (f : Param → ℝ)
    (aff : ∀ (c : ℝ) (x y z : Param), f (c • (x-y)+z) = c*(f x - f y)+f z)
    (p : Param) (hp : f p ≠ 0) : MeasureTheory.volume {q | f q = 0} = 0 := by
  let s : AffineSubspace ℝ Param := {
    carrier := {q | f q = 0}
    smul_vsub_vadd_mem := by
      intro c x y z hx hy hz
      change f (c • (x-y)+z) = 0
      rw [aff,show f x = 0 from hx,show f y = 0 from hy,show f z = 0 from hz]
      ring }
  refine Measure.addHaar_affineSubspace _ s (fun h => hp ?_)
  exact show p ∈ s from h.symm ▸ (show p ∈ (⊤ : AffineSubspace ℝ Param) from trivial)

private theorem affine_coord (c : ℝ) (x y z : Param) (i : Idx) :
    point (c • (x-y)+z) i = c*(point x i - point y i)+point z i := by
  fin_cases i <;> simp [point] <;> ring

private theorem lateral_null (i : Idx) : MeasureTheory.volume {q | point q i = 0} = 0 := by
  exact plane_null _ (fun c x y z => affine_coord c x y z i) (fun _ => 1/4)
    (by fin_cases i <;> norm_num [point])

private theorem rim_null (A : Realization.Gram) (i : Idx) :
    MeasureTheory.volume {q | row A (point q) i = 0} = 0 := by
  refine plane_null _ ?_ 0 ?_
  · intro c x y z
    simp only [row,affine_coord,add_mul,mul_assoc,sub_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum]
  · have ne : A.g i 0 ≠ 0 := by
      by_cases h : i = 0
      · rw [h,A.diag]
        norm_num
      · linarith [A.off i 0 h]
    simpa [row,point,Fin.sum_univ_four] using ne

def wall (A : Realization.Gram) : Set (Piece A) :=
  {x | ∃ i, x.val i = 0 ∨ row A x.val i = 0}

theorem wall_compact (A : Realization.Gram) : IsCompact (wall A) := by
  apply IsClosed.isCompact
  unfold wall
  rw [setOf_exists]
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [setOf_or]
  have hc (j) : Continuous (fun x : Piece A => x.val j) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isClosed_eq (hc i) continuous_const).union
    (isClosed_eq (continuous_finset_sum _ (fun j _ => (hc j).mul continuous_const)) continuous_const)

theorem wall_null (A : Realization.Gram) :
    measure A (representative A ⁻¹' wall A) = 0 := by
  apply measure_ac
  rw [Measure.restrict_apply' (region_compact A).measurableSet]
  apply measure_mono_null (t := ⋃ i, {q | point q i = 0} ∪ {q | row A (point q) i = 0})
  · rintro p ⟨⟨i,hi⟩,hp⟩
    rw [representative_val A hp] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  exact measure_iUnion_null (fun i => measure_union_null (lateral_null i) (rim_null A i))

variable (c : Compatible P G)

def skeleton : Set (Glued c) := ⋃ t, Spec.point c t '' wall (G t)

theorem mem_skeleton (t : T) (x : Piece (G t)) :
    Spec.point c t x ∈ skeleton c ↔ x ∈ wall (G t) := by
  constructor
  · intro h
    obtain ⟨u,y,hy,eq⟩ := mem_iUnion.mp h
    refine seam_property c (fun p => p.2 ∈ wall (G p.1)) ?_ eq hy
    rintro _ _ ⟨t,i,z⟩ _
    exact ⟨P.label t i i,.inl (((c t i).faceEquiv z).property.2)⟩
  exact fun h => mem_iUnion.mpr ⟨t,x,h,rfl⟩

theorem boundary_subset : Spec.boundary c ⊆ skeleton c := by
  rintro _ ⟨t,x,i,hi,rfl⟩
  exact (mem_skeleton c t x).mpr ⟨i,.inr hi⟩

theorem seams_subset {x y : Pieces G} (h : Seam c x y) :
    Quot.mk (Seam c) x ∈ skeleton c := by
  cases h with
  | face t i x => exact (mem_skeleton c t _).mpr ⟨i,.inl x.property.2⟩

variable [Fintype T]

theorem skeleton_compact : IsCompact (skeleton c) :=
  isCompact_iUnion fun t => (wall_compact (G t)).image
    (show Continuous (Spec.point c t) from continuous_quot_mk.comp continuous_sigmaMk)

theorem skeleton_null : markedMeasure c (skeleton c) = 0 := by
  letI : T2Space (Glued c) := glued_t2 _
  letI : MeasurableSpace (Glued c) := borel (Glued c)
  letI : BorelSpace (Glued c) := ⟨rfl⟩
  change gluedMeasure c (skeleton c) = _
  rw [glued_apply c (skeleton_compact c).measurableSet]
  refine Finset.sum_eq_zero fun t _ => ?_
  have eq : project c t ⁻¹' skeleton c = representative (G t) ⁻¹' wall (G t) :=
    Set.ext (fun p => mem_skeleton c t _)
  rw [eq,wall_null]

theorem boundary_null : markedMeasure c (Spec.boundary c) = 0 :=
  measure_mono_null (boundary_subset c) (skeleton_null c)

end CFMPA.Review.Volume
#print axioms CFMPA.Review.Volume.skeleton_null
#print axioms CFMPA.Review.Volume.boundary_null
