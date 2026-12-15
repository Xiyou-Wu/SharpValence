import Lean_Code.Foundations.Geometry.TopOrientPieces

noncomputable section
namespace CFMP7.TopOrient
open Realization Kernel Equiv Set Topology

def zone (idx : Idx) (perm : Perm Idx) : Set Model :=
  collar idx ∩ (across idx perm ⁻¹' collar (perm idx))

theorem zone_open (idx : Idx) (perm : Perm Idx) : IsOpen (zone idx perm) :=
  (collar_open idx).inter ((collar_open _).preimage (across idx perm).continuous)

theorem zone_face {pt : Model} {idx : Idx} (perm : Perm Idx)
    (mem : pt.val ∈ Spec.Orientation.regular) (zero : pt.val idx = 0) : pt ∈ zone idx perm := by
  have near : pt ∈ collar idx := by
    intro coord
    refine ⟨(mem.2.1 coord).2, fun ne => ?_⟩
    have pos := mem.2.2 coord idx ne
    rw [zero, add_zero] at pos
    exact ⟨pos, zero.symm ▸ pos⟩
  refine ⟨near, ?_⟩
  change across idx perm pt ∈ collar (perm idx)
  intro coord
  obtain ⟨other, rfl⟩ := perm.surjective coord
  rw [across_val, Spec.Orientation.transition_face _ _ zero, move_at, move_at]
  exact ⟨(near other).1, fun ne => (near other).2 (fun same => ne (congrArg perm same))⟩

variable {Tiles : Type} (pairing : Pairing Tiles) (tile : Tiles) (idx : Idx)

local notation "partner" => pairing.mate tile idx
local notation "permute" => pairing.label tile idx
local notation "changeOf" => across idx permute
local notation "seamDomain" => zone idx permute

def unfoldFace (pt : Model) : FixedCore pairing :=
  if 0 ≤ pt.val idx then proj pairing tile pt else proj pairing partner (changeOf pt)

variable {pt : Model}

theorem unfoldFace_left (pos : 0 ≤ pt.val idx) :
    unfoldFace pairing tile idx pt = proj pairing tile pt := if_pos pos

theorem unfoldFace_right (mem : pt ∈ seamDomain) (neg : pt.val idx ≤ 0) :
    unfoldFace pairing tile idx pt = proj pairing partner (changeOf pt) := by
  rcases neg.eq_or_lt with eq | lt
  · rw [unfoldFace_left _ _ _ eq.ge]
    exact Quot.sound (zero_seam pairing tile mem.1 eq)
  exact if_neg lt.not_ge

theorem unfoldFace_cont : ContinuousOn (unfoldFace pairing tile idx) seamDomain := by
  unfold unfoldFace
  apply ContinuousOn.if
  · rintro arg ⟨mem, edge⟩
    have zero : 0 = arg.val idx := frontier_le_subset_eq continuous_const (coord_cont idx) edge
    exact Quot.sound (zero_seam pairing tile mem.1 zero.symm)
  · rw [(isClosed_le continuous_const (coord_cont idx)).closure_eq]
    exact proj_cont pairing tile fun _ mem => collar_block mem.1.1 mem.2
  · simp only [not_le]
    refine (proj_cont pairing partner (domain := {arg | Block standard arg.val})
      (fun _ mem => mem)).comp (changeOf).continuous.continuousOn ?_
    rintro arg ⟨mem, side⟩
    have neg : arg.val idx ≤ 0 := closure_lt_subset_le (coord_cont idx) continuous_const side
    exact collar_block mem.2 (by rw [across_normal]; exact neg_nonneg.mpr neg)

theorem unfoldFace_read (mem : pt ∈ seamDomain) (rep : Reps Tiles) :
    unfoldFace pairing tile idx pt = Quot.mk (Seam (standard_compatible pairing)) rep ↔
    rep.1 = tile ∧ coords rep.2 = pt ∨ rep.1 = partner ∧ coords rep.2 = changeOf pt := by
  constructor
  · intro same
    rcases lt_trichotomy (pt.val idx) 0 with neg | zero | pos
    · rw [unfoldFace_right _ _ _ mem neg.le] at same
      have strict := collar_inside (pt := changeOf pt) mem.2
        (by rw [across_normal]; exact neg_pos.mpr neg)
      exact .inr (single_read pairing partner (inside_block strict) (fun coord => (strict coord).1) same)
    · rw [unfoldFace_left _ _ _ zero.ge] at same
      exact zero_read pairing tile mem.1 zero same
    · rw [unfoldFace_left _ _ _ pos.le] at same
      have strict := collar_inside mem.1 pos
      exact .inl (single_read pairing tile (inside_block strict) (fun coord => (strict coord).1) same)
  rintro (⟨label, read⟩ | ⟨label, read⟩)
  · have pos : 0 ≤ pt.val idx := by rw [← read]; exact rep.2.property.nonneg idx
    exact (unfoldFace_left _ _ _ pos).trans (proj_read pairing tile label read)
  · have pos : 0 ≤ (changeOf pt).val (permute idx) := by
      rw [← read]
      exact rep.2.property.nonneg _
    rw [across_normal, neg_nonneg] at pos
    exact (unfoldFace_right _ _ _ mem pos).trans (proj_read pairing partner label read)

private theorem distinct_sheets {left right : Model} (first : left ∈ seamDomain)
    (second : right ∈ seamDomain) (same : partner = tile) (eq : left = changeOf right) : False := by
  have near : changeOf right ∈ collar idx := eq ▸ first.1
  have unique := collar_unique near second.2
  exact ((pairing.free tile idx).resolve_left (not_not.mpr same)) unique.symm

theorem unfoldFace_inj : InjOn (unfoldFace pairing tile idx) seamDomain := by
  intro left first right second same
  obtain ⟨rep, eq⟩ := Quot.mk_surjective (unfoldFace pairing tile idx right)
  have readL := (unfoldFace_read pairing tile idx first rep).mp (same.trans eq.symm)
  have readR := (unfoldFace_read pairing tile idx second rep).mp eq.symm
  rcases readL with ⟨labelL, posL⟩ | ⟨labelL, posL⟩ <;>
    rcases readR with ⟨labelR, posR⟩ | ⟨labelR, posR⟩
  · exact posL.symm.trans posR
  · exact (distinct_sheets pairing tile idx first second (labelR.symm.trans labelL)
      (posL.symm.trans posR)).elim
  · exact (distinct_sheets pairing tile idx second first (labelL.symm.trans labelR)
      (posR.symm.trans posL)).elim
  · exact (changeOf).injective (posL.symm.trans posR)

theorem seam_chart : Chart (unfoldFace pairing tile idx) seamDomain := by
  refine ⟨zone_open _ _, unfoldFace_cont _ _ _, unfoldFace_inj _ _ _, ?_⟩
  intro region op sub
  let quotient := Quot.mk (Seam (standard_compatible pairing))
  have eq : quotient ⁻¹' (unfoldFace pairing tile idx '' region) =
      sheet tile region ∪ sheet partner (changeOf '' region) := by
    ext rep
    constructor
    · rintro ⟨arg, mem, same⟩
      rcases (unfoldFace_read pairing tile idx (sub mem) rep).mp same with
          ⟨label, read⟩ | ⟨label, read⟩
      · exact .inl ⟨label, read.symm ▸ mem⟩
      · exact .inr ⟨label, arg, mem, read.symm⟩
    rintro (⟨label, mem⟩ | ⟨label, arg, mem, read⟩)
    · exact ⟨_, mem, (unfoldFace_read pairing tile idx (sub mem) rep).mpr (.inl ⟨label, rfl⟩)⟩
    · exact ⟨_, mem, (unfoldFace_read pairing tile idx (sub mem) rep).mpr (.inr ⟨label, read.symm⟩)⟩
  change IsOpen (quotient ⁻¹' (unfoldFace pairing tile idx '' region))
  rw [eq]
  exact (sheet_open tile op).union (sheet_open partner ((changeOf).isOpenMap _ op))

theorem seam_embedding : IsOpenEmbedding ((seamDomain).restrict (unfoldFace pairing tile idx)) :=
  (seam_chart pairing tile idx).embedding

end CFMP7.TopOrient
