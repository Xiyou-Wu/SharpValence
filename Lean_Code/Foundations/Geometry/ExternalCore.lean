import Lean_Code.Foundations.Geometry.AffineCore

noncomputable section
namespace CFMP7.External
open Realization Spec Kernel

variable {Tiles Space : Type} {pairing : Pairing Tiles} {source target : Tiles → Gram}
  {cut : Compatible pairing target} {proj : Pieces target → Space}

def rim (proj : Pieces target → Space) : Set Space :=
  {pt | ∃ (tile : Tiles) (rep : Piece (target tile)) (idx : Idx),
    row (target tile) rep.val idx = 0 ∧ proj ⟨tile, rep⟩ = pt}

structure Presentation [TopologicalSpace Space] (cut : Compatible pairing target)
    (proj : Pieces target → Space) : Prop where
  continuous : Continuous proj
  onto : Function.Surjective proj
  fiber : ∀ left right, proj left = proj right ↔ Relation.EqvGen (Seam cut) left right

theorem quotient_presentation (cut : Compatible pairing target) :
    Presentation cut (Quot.mk (Seam cut)) :=
  ⟨continuous_quot_mk, Quot.mk_surjective, fun _ _ => ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩⟩

private theorem raw_trans {start : Gram} (middle finish : Gram) {vec : Vec}
    (valid : Block start vec) : raw middle finish (raw start middle vec) = raw start finish vec := by
  by_cases dominant : ∃ idx, 0 < excess vec idx
  · obtain ⟨idx, pos⟩ := dominant
    let moved := raw start middle vec
    have fixed (other) (ne : other ≠ idx) : moved other = vec other :=
      raw_fixed start middle (other_small valid.nonneg pos ne)
    have src := width_pos start valid idx
    have mid := width_pos middle valid idx
    have value : moved idx = vec idx - excess vec idx +
        excess vec idx * (width middle vec idx / width start vec idx) := by
      simp [moved, raw, max_eq_left pos.le]
    have shift : excess moved idx = excess vec idx * (width middle vec idx / width start vec idx) := by
      have diff := mass_change fixed
      unfold excess at *
      linarith only [diff, value]
    have active : 0 < excess moved idx := shift.symm ▸ mul_pos pos (div_pos mid src)
    change raw middle finish moved = _
    funext other
    by_cases ne : other ≠ idx
    · have nonneg : ∀ coord, 0 ≤ moved coord := (raw_facts middle valid).1
      rw [raw_fixed _ _ (other_small nonneg active ne), fixed other ne,
        raw_fixed _ _ (other_small valid.nonneg pos ne)]
    rw [not_ne_iff.mp ne]
    unfold raw
    rw [max_eq_left active.le, max_eq_left pos.le, width_fixed middle fixed,
      width_fixed finish fixed, shift, value]
    field_simp
    ring
  · push Not at dominant
    have unchanged (left right : Gram) : raw left right vec = vec :=
      funext fun idx => raw_fixed left right (dominant idx)
    rw [unchanged, unchanged, unchanged]

theorem change_trans {start : Gram} (middle finish : Gram) {vec : Vec} (valid : Block start vec) :
    changeBlock middle finish (changeBlock start middle vec) = changeBlock start finish vec := by
  have pos := (raw_facts middle valid).2.1
  unfold changeBlock project
  rw [raw_scale _ _ _ (inv_pos.mpr pos), raw_trans middle finish valid]
  funext idx
  simp only [scale, mass, ← Finset.mul_sum]
  unfold mass at pos
  field_simp

namespace Presentation
variable [TopologicalSpace Space] (data : Presentation cut proj)

include data in
theorem respects (left right : Pieces target) (step : Seam cut left right) :
    proj left = proj right :=
  (data.fiber left right).mpr (.rel _ _ step)

def descend : Glued cut → Space := Quot.lift proj data.respects

theorem bijective : Function.Bijective data.descend := by
  constructor
  · intro left right
    induction left using Quot.inductionOn with
    | _ first =>
      induction right using Quot.inductionOn with
      | _ second =>
        exact fun same => Quot.eqvGen_sound ((data.fiber first second).mp same)
  · intro pt
    obtain ⟨rep, rfl⟩ := data.onto pt
    exact ⟨Quot.mk _ rep, rfl⟩

variable [Finite Tiles] [T2Space Space]

def homeo : Glued cut ≃ₜ Space := by
  letI := glued_compact cut
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective data.descend data.bijective)
    (continuous_quot_lift data.respects data.continuous)

theorem homeo_mk (rep : Pieces target) : data.homeo (Quot.mk (Seam cut) rep) = proj rep := rfl

theorem homeo_boundary (pt : Glued cut) : data.homeo pt ∈ rim proj ↔ pt ∈ boundary cut := by
  constructor
  · rintro ⟨tile, rep, idx, zero, same⟩
    exact ⟨tile, rep, idx, zero, data.homeo.injective same⟩
  · rintro ⟨tile, rep, idx, zero, rfl⟩
    exact ⟨tile, rep, idx, zero, rfl⟩

include data in
theorem rim_iff (tile : Tiles) (rep : Piece (target tile)) :
    proj ⟨tile, rep⟩ ∈ rim proj ↔ ∃ idx, row (target tile) rep.val idx = 0 :=
  (data.homeo_boundary (point cut tile rep)).trans (point_boundary cut tile rep)

def marked (glue : Compatible pairing source) : Glued glue ≃ₜ Space :=
  (gluedHomeomorph glue cut).trans data.homeo

theorem marked_mk (glue : Compatible pairing source) (rep : Pieces source) :
    data.marked glue (Quot.mk (Seam glue) rep) = proj (overall source target rep) := rfl

theorem marked_via {intermediate : Tiles → Gram} (glue : Compatible pairing source)
    (via : Compatible pairing intermediate) (pt : Glued glue) :
    data.marked via (gluedHomeomorph glue via pt) = data.marked glue pt := by
  induction pt using Quot.inductionOn with
  | _ rep =>
    obtain ⟨tile, val⟩ := rep
    apply congrArg proj
    apply congrArg (@Sigma.mk Tiles (fun label => Piece (target label)) tile)
    exact Subtype.ext (change_trans (intermediate tile) (target tile) val.property)

private theorem marked_image (glue : Compatible pairing source) (tile : Tiles)
    (before : Set (Piece (source tile))) (after : Set (Piece (target tile)))
    (agree : ∀ rep, blockHomeomorph _ _ rep ∈ after ↔ rep ∈ before) :
    data.marked glue '' (point glue tile '' before) =
      (fun rep => proj ⟨tile, rep⟩) '' after := by
  ext pt
  constructor
  · rintro ⟨_, ⟨rep, mem, rfl⟩, rfl⟩
    exact ⟨_, (agree rep).mpr mem, rfl⟩
  · rintro ⟨rep, mem, rfl⟩
    obtain ⟨val, rfl⟩ := (blockHomeomorph (source tile) (target tile)).surjective rep
    exact ⟨_, ⟨val, (agree val).mp mem, rfl⟩, rfl⟩

theorem marked_face (glue : Compatible pairing source) (tile : Tiles) (idx : Idx) :
    data.marked glue '' (point glue tile '' {rep | rep.val idx = 0}) =
      (fun rep : Piece (target tile) => proj ⟨tile, rep⟩) '' {rep | rep.val idx = 0} :=
  data.marked_image glue tile _ _ fun rep => change_zero_iff _ rep.property

theorem marked_cut (glue : Compatible pairing source) (tile : Tiles) (idx : Idx) :
    data.marked glue '' (point glue tile '' {rep | row (source tile) rep.val idx = 0}) =
      (fun rep : Piece (target tile) => proj ⟨tile, rep⟩) ''
        {rep | row (target tile) rep.val idx = 0} :=
  data.marked_image glue tile _ _ fun rep => change_cut_iff _ rep.property

theorem marked_boundary (glue : Compatible pairing source) (pt : Glued glue) :
    data.marked glue pt ∈ rim proj ↔ pt ∈ boundary glue := by
  induction pt using Quot.inductionOn with
  | _ rep =>
    obtain ⟨tile, val⟩ := rep
    exact (data.rim_iff tile (blockHomeomorph _ _ val)).trans
      ((exists_congr fun _ => change_cut_iff _ val.property).trans
        (point_boundary glue tile val).symm)

include data in
theorem from_fixed : ∃ equiv : FixedCore pairing ≃ₜ Space,
    (∀ rep, equiv (Quot.mk (Seam (standard_compatible pairing)) rep) =
      proj (overall _ target rep)) ∧
    ∀ pt, equiv pt ∈ rim proj ↔ pt ∈ boundary (standard_compatible pairing) :=
  ⟨data.marked _, data.marked_mk _, data.marked_boundary _⟩

include data in
theorem from_cutoff {level : ℝ} (lower : 1/2 < level) (upper : level < 1) :
    let glue := cutoff_compatible lower upper pairing
    ∃ equiv : Glued glue ≃ₜ Space,
      (∀ rep, equiv (Quot.mk (Seam glue) rep) = proj (overall _ target rep)) ∧
      ∀ pt, equiv pt ∈ rim proj ↔ pt ∈ boundary glue :=
  ⟨data.marked _, data.marked_mk _, data.marked_boundary _⟩

theorem cutoff_rim {level : ℝ} {lower : 1/2 < level} {upper : level < 1}
    {out : Pieces (fun _ : Tiles => cutoff level lower upper) → Space}
    (given : Presentation (cutoff_compatible lower upper pairing) out)
    (tile : Tiles) (rep : Piece (cutoff level lower upper)) :
    out ⟨tile, rep⟩ ∈ rim out ↔ ∃ idx, rep.val idx = level := by
  rw [given.rim_iff]
  refine exists_congr fun idx => ?_
  have eqn := cutoff_row lower upper rep.val idx
  rw [show mass rep.val = 1 from rep.property.total, mul_one] at eqn
  conv_rhs => rw [← sub_eq_zero, ← eqn, mul_eq_zero, or_iff_right (by linarith : 1 - level ≠ 0)]

theorem fixed_rim {out : Pieces (fun _ : Tiles => standard) → Space}
    (given : Presentation (standard_compatible pairing) out)
    (tile : Tiles) (rep : Piece standard) :
    out ⟨tile, rep⟩ ∈ rim out ↔ ∃ idx, rep.val idx = 2/3 := by
  rw [given.rim_iff]
  refine exists_congr fun idx => ?_
  rw [standard_row, show mass rep.val = 1 from rep.property.total]
  constructor <;> intro eqn <;> linarith

end Presentation
end CFMP7.External
