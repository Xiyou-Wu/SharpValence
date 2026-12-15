import Lean_Code.Foundations.Geometry.TopOrientSeam
import Lean_Code.Foundations.Geometry.ExternalCore

noncomputable section
namespace CFMP7.TopOrient
open Realization Kernel Equiv Set Topology

def transverse (idx : Idx) (pt : Model) (time : ℝ) : Model :=
  ⟨fun coord => pt.val coord - time + (if coord = idx then 4*time else 0), by
    have total := pt.property
    unfold mass at *
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, total, Idx]⟩

theorem transverse_cont (idx : Idx) (pt : Model) : Continuous (transverse idx pt) := by
  unfold transverse
  apply Continuous.subtype_mk
  apply continuous_pi
  intro coord
  split_ifs <;> fun_prop

theorem transverse_zero (idx : Idx) (pt : Model) : transverse idx pt 0 = pt := by
  ext coord
  simp [transverse]

theorem crosses {idx : Idx} {pt : Model} (zero : pt.val idx = 0) {domain : Set Model}
    (op : IsOpen domain) (mem : pt ∈ domain) :
    ∃ part ⊆ domain, IsPreconnected part ∧ pt ∈ part ∧
      (∃ left ∈ part, 0 < left.val idx) ∧ (∃ right ∈ part, right.val idx < 0) := by
  have atZero : 0 ∈ transverse idx pt ⁻¹' domain := by
    rw [mem_preimage, transverse_zero]
    exact mem
  obtain ⟨radius, pos, sub⟩ := Metric.isOpen_iff.mp (op.preimage (transverse_cont idx pt)) _ atZero
  refine ⟨transverse idx pt '' Metric.ball 0 radius, image_subset_iff.mpr sub,
    (convex_ball (0 : ℝ) radius).isPreconnected.image _ (transverse_cont idx pt).continuousOn,
    ⟨0, Metric.mem_ball_self pos, transverse_zero _ _⟩,
    ⟨_, mem_image_of_mem _ (show radius / 2 ∈ Metric.ball (0 : ℝ) radius from ?_), ?_⟩,
    ⟨_, mem_image_of_mem _ (show -(radius / 2) ∈ Metric.ball (0 : ℝ) radius from ?_), ?_⟩⟩
  all_goals simp [Metric.mem_ball, transverse, zero, abs_of_pos pos]; linarith

variable {Tiles : Type} {pairing : Pairing Tiles} (orient : Orientation (FixedCore pairing))
  (tile : Tiles) (idx : Idx)

local notation "partner" => pairing.mate tile idx
local notation "permute" => pairing.label tile idx
local notation "seamDomain" => zone idx permute
local notation "chartMap" => unfoldFace pairing tile idx

def color : ℤˣ := orient.sign (proj pairing tile) center

theorem interior_sign {pt : Model} (mem : pt ∈ inside) :
    orient.sign (proj pairing tile) pt = color orient tile :=
  orient.component (inside_chart pairing tile) (Subset.refl inside) inside_connected mem center_inside

theorem positive_sign {pt : Model} (mem : pt ∈ seamDomain) (pos : 0 < pt.val idx) :
    orient.sign chartMap pt = color orient tile := by
  have valid := (seam_chart pairing tile idx).restrict
    ((zone_open _ _).inter (isOpen_lt (continuous_const (y := 0)) (coord_cont idx))) inter_subset_left
  have agree : EqOn chartMap (proj pairing tile) (seamDomain ∩ {arg | 0 < arg.val idx}) :=
    fun _ arg => unfoldFace_left pairing tile idx arg.2.le
  exact (orient.germ valid agree ⟨mem, pos⟩).trans (interior_sign orient tile (collar_inside mem.1 pos))

theorem negative_sign {pt : Model} (mem : pt ∈ seamDomain) (neg : pt.val idx < 0) :
    orient.sign chartMap pt = -(color orient partner * Perm.sign permute) := by
  have valid := (seam_chart pairing tile idx).restrict
    ((zone_open _ _).inter (isOpen_lt (coord_cont idx) (continuous_const (y := 0)))) inter_subset_left
  have agree : EqOn chartMap (proj pairing partner ∘ across idx permute)
      (seamDomain ∩ {arg | arg.val idx < 0}) :=
    fun _ arg => unfoldFace_right pairing tile idx arg.1 arg.2.le
  have strict := collar_inside (pt := across idx permute pt) mem.2
    (by rw [across_normal]; exact neg_pos.mpr neg)
  rw [orient.germ valid agree (pt := pt) ⟨mem, neg⟩,
    orient.across_sign (inside_chart pairing partner) idx permute strict,
    interior_sign orient partner strict]

theorem open_face_sign {pt : Model} (mem : pt.val ∈ Spec.Orientation.regular)
    (zero : pt.val idx = 0) :
    orient.sign chartMap pt = color orient tile ∧
    orient.sign chartMap pt = -(color orient partner * Perm.sign permute) := by
  have valid := seam_chart pairing tile idx
  obtain ⟨part, sub, conn, atPt, ⟨left, first, pos⟩, ⟨right, second, neg⟩⟩ :=
    crosses zero valid.opened (zone_face permute mem zero)
  exact ⟨(orient.component valid sub conn atPt first).trans (positive_sign orient tile idx (sub first) pos),
    (orient.component valid sub conn atPt second).trans (negative_sign orient tile idx (sub second) neg)⟩

theorem color_law : color orient partner * Perm.sign permute = -color orient tile := by
  have mem := Spec.Orientation.midpoint_regular idx
  let pt : Model := ⟨_, mem.1⟩
  have both := open_face_sign orient tile idx (pt := pt) mem (by simp [pt, Spec.Orientation.midpoint])
  rw [← both.1, both.2, neg_neg]

include orient in
theorem faceSigns : Spec.FaceSigns pairing := ⟨color orient, color_law orient⟩

include orient in
theorem orientable : Spec.Orientable pairing := (Spec.orientable_iff_faceSigns _).mpr (faceSigns orient)

theorem density :
    0 < ((color orient tile : ℤ) : ℝ) * (Spec.Orientation.transition idx permute).det *
      ((color orient partner : ℤ) : ℝ) := by
  have relation : ((color orient partner : ℤ) : ℝ) * ((Perm.sign permute : ℤ) : ℝ) =
      -((color orient tile : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun unit : ℤˣ => (unit : ℤ)) (color_law orient tile idx)
  rw [Spec.Orientation.transition_det, mul_assoc, neg_mul, mul_comm _ (((color orient partner : ℤ) : ℝ)),
    relation, neg_neg]
  rcases Int.units_eq_one_or (color orient tile) with eq | eq <;> norm_num [eq]

include orient in
theorem regular_orientation : Spec.Orientation.RegularOrientation pairing := by
  refine ⟨fun label _ => ((color orient label : ℤ) : ℝ), fun _ => continuousOn_const, ?_,
    fun label coord _ _ _ => density orient label coord⟩
  intro label _ _
  rcases Int.units_eq_one_or (color orient label) with eq | eq <;> norm_num [eq]

theorem from_external [Finite Tiles] {Space : Type} [TopologicalSpace Space] [T2Space Space]
    {target : Tiles → Gram} {cut : Compatible pairing target} {out : Pieces target → Space}
    (data : External.Presentation cut out) (given : Orientation Space) :
    Spec.FaceSigns pairing ∧ Spec.Orientable pairing ∧ Spec.Orientation.RegularOrientation pairing := by
  let transported : Orientation (FixedCore pairing) :=
    given.pull (data.marked (standard_compatible pairing)).isOpenEmbedding
  exact ⟨faceSigns transported, orientable transported, regular_orientation transported⟩

end CFMP7.TopOrient
