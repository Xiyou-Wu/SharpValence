import Lean_Code.Foundations.Geometry.TopOrientAffine
import Lean_Code.Foundations.Geometry.SeamFiber

noncomputable section
namespace CFMP7.TopOrient
open Realization Kernel Set Topology

def inside : Set Model := {pt | ∀ coord, 0 < pt.val coord ∧ pt.val coord < 2/3}

def center : Model := ⟨fun _ => 1/4, by norm_num [mass, Idx]⟩

theorem center_inside : center ∈ inside := fun _ => by norm_num [center]

theorem inside_open : IsOpen inside := by
  unfold inside
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun coord => (isOpen_lt continuous_const (coord_cont coord)).inter
    (isOpen_lt (coord_cont coord) continuous_const)

theorem inside_connected : IsPreconnected inside := by
  have inducing : IsInducing (Subtype.val : Model → Vec) := ⟨rfl⟩
  apply inducing.isPreconnected_image.mp
  suffices convex : Convex ℝ (Subtype.val '' inside) from convex.isPreconnected
  rintro _ ⟨left, hl, rfl⟩ _ ⟨right, hr, rfl⟩ aa bb ha hb sum
  have total : mass (aa • left.val + bb • right.val) = 1 := by
    have first := left.property
    have second := right.property
    unfold mass at *
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      first, second, mul_one, sum]
  refine ⟨⟨_, total⟩, fun coord => ?_, rfl⟩
  change aa * left.val coord + bb * right.val coord ∈ Ioo (0 : ℝ) (2/3)
  exact convex_Ioo (𝕜 := ℝ) _ _ (hl coord) (hr coord) ha hb sum

theorem inside_block {pt : Model} (mem : pt ∈ inside) : Block standard pt.val :=
  (standard_block _).mpr ⟨fun coord => (mem coord).1.le, pt.property, fun coord => (mem coord).2.le⟩

def coords (rep : Piece standard) : Model := ⟨rep.val, rep.property.total⟩

theorem coords_cont : Continuous coords := continuous_subtype_val.subtype_mk _

def asPiece (pt : Model) : Piece standard := by
  classical
  exact if valid : Block standard pt.val then ⟨pt.val, valid⟩ else ⟨center.val, inside_block center_inside⟩

theorem asPiece_val {pt : Model} (valid : Block standard pt.val) : (asPiece pt).val = pt.val := by
  simp [asPiece, valid]

theorem coords_asPiece {pt : Model} (valid : Block standard pt.val) : coords (asPiece pt) = pt :=
  Subtype.ext (asPiece_val valid)

theorem asPiece_coords (rep : Piece standard) : asPiece (coords rep) = rep :=
  Subtype.ext (asPiece_val (pt := coords rep) rep.property)

variable {Tiles : Type} (pairing : Pairing Tiles) (tile : Tiles)

abbrev Reps (Tiles : Type) := Pieces (fun _ : Tiles => standard)

def proj (pt : Model) : FixedCore pairing := Spec.point (standard_compatible pairing) tile (asPiece pt)

theorem proj_cont {domain : Set Model} (sub : ∀ pt ∈ domain, Block standard pt.val) :
    ContinuousOn (proj pairing tile) domain := by
  have piece : ContinuousOn asPiece domain := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    exact (continuous_subtype_val.comp continuous_subtype_val).congr
      (fun arg => (asPiece_val (sub _ arg.property)).symm)
  have incl : Continuous (@Sigma.mk Tiles (fun _ => Piece standard) tile) := continuous_sigmaMk
  exact (continuous_quot_mk.comp incl).comp_continuousOn piece

def sheet (domain : Set Model) : Set (Reps Tiles) :=
  {rep | rep.1 = tile ∧ coords rep.2 ∈ domain}

theorem sheet_open {domain : Set Model} (op : IsOpen domain) : IsOpen (sheet tile domain) := by
  have eq : sheet tile domain = (@Sigma.mk Tiles (fun _ => Piece standard) tile) ''
      (coords ⁻¹' domain) := by
    ext rep
    constructor
    · rintro ⟨same, mem⟩
      exact ⟨rep.2, mem, by rw [← same]⟩
    · rintro ⟨arg, mem, rfl⟩
      exact ⟨rfl, mem⟩
  rw [eq]
  exact isOpenMap_sigmaMk _ (op.preimage coords_cont)

theorem proj_read {pt : Model} {rep : Reps Tiles} (same : rep.1 = tile) (atPt : coords rep.2 = pt) :
    proj pairing tile pt = Quot.mk (Seam (standard_compatible pairing)) rep := by
  rw [← same, ← atPt]
  unfold proj Spec.point
  rw [asPiece_coords]

private theorem seam_coord {left right : Reps Tiles}
    (step : Seam (standard_compatible pairing) left right) : ∃ coord, left.2.val coord = 0 := by
  cases step with
  | face _ idx arg => exact ⟨idx, arg.property.2⟩

theorem single_read {pt : Model} {rep : Reps Tiles} (valid : Block standard pt.val)
    (pos : ∀ coord, 0 < pt.val coord)
    (same : proj pairing tile pt = Quot.mk (Seam (standard_compatible pairing)) rep) :
    rep.1 = tile ∧ coords rep.2 = pt := by
  have reg : regular (G := fun _ : Tiles => standard) ⟨tile, asPiece pt⟩ := by
    intro coord other zero
    exact ((pos coord).ne' (by rw [← asPiece_val valid]; exact zero)).elim
  rcases (regular_fiber (standard_compatible pairing) reg).mp same with rfl | step
  · exact ⟨rfl, coords_asPiece valid⟩
  obtain ⟨coord, zero⟩ := seam_coord pairing step
  exact ((pos coord).ne' (by rw [← asPiece_val valid]; exact zero)).elim

theorem inside_chart : Chart (proj pairing tile) inside := by
  refine ⟨inside_open, proj_cont pairing tile (fun _ mem => inside_block mem), ?_, ?_⟩
  · intro left hl right hr same
    have read := single_read pairing tile (rep := ⟨tile, asPiece right⟩) (inside_block hl)
      (fun coord => (hl coord).1) same
    exact read.2.symm.trans (coords_asPiece (inside_block hr))
  intro region op sub
  let quotient := Quot.mk (Seam (standard_compatible pairing))
  have eq : quotient ⁻¹' (proj pairing tile '' region) = sheet tile region := by
    ext rep
    constructor
    · rintro ⟨pt, mem, same⟩
      obtain ⟨tileEq, coordEq⟩ := single_read pairing tile (inside_block (sub mem))
        (fun coord => (sub mem coord).1) same
      exact ⟨tileEq, coordEq.symm ▸ mem⟩
    · rintro ⟨tileEq, mem⟩
      exact ⟨_, mem, proj_read pairing tile tileEq rfl⟩
  change IsOpen (quotient ⁻¹' (proj pairing tile '' region))
  rw [eq]
  exact sheet_open tile op

def collar (idx : Idx) : Set Model :=
  {pt | ∀ coord, pt.val coord < 2/3 ∧ (coord ≠ idx → 0 < pt.val coord ∧ pt.val idx < pt.val coord)}

theorem collar_open (idx : Idx) : IsOpen (collar idx) := by
  unfold collar
  rw [setOf_forall]
  apply isOpen_iInter_of_finite
  intro coord
  apply (isOpen_lt (coord_cont coord) continuous_const).inter
  by_cases same : coord = idx
  · simp [same]
    exact isOpen_univ
  simp only [same, ne_eq, not_false_eq_true, true_implies]
  exact (isOpen_lt continuous_const (coord_cont coord)).inter (isOpen_lt (coord_cont idx) (coord_cont coord))

variable {idx : Idx} {pt : Model}

theorem collar_block (mem : pt ∈ collar idx) (pos : 0 ≤ pt.val idx) : Block standard pt.val := by
  refine (standard_block _).mpr ⟨fun coord => ?_, pt.property, fun coord => (mem coord).1.le⟩
  by_cases same : coord = idx
  · rwa [same]
  exact ((mem coord).2 same).1.le

theorem collar_inside (mem : pt ∈ collar idx) (pos : 0 < pt.val idx) : pt ∈ inside := by
  intro coord
  refine ⟨?_, (mem coord).1⟩
  by_cases same : coord = idx
  · rwa [same]
  exact ((mem coord).2 same).1

theorem collar_unique {other : Idx} (first : pt ∈ collar idx) (second : pt ∈ collar other) :
    idx = other := by
  by_contra ne
  exact ((first other).2 (Ne.symm ne)).2.not_ge ((second idx).2 ne).2.le

theorem zero_seam (mem : pt ∈ collar idx) (zero : pt.val idx = 0) :
    Seam (standard_compatible pairing) ⟨tile, asPiece pt⟩
      ⟨pairing.mate tile idx, asPiece (across idx (pairing.label tile idx) pt)⟩ := by
  let face : Face standard idx := ⟨pt.val, collar_block mem zero.ge, zero⟩
  let partner := (standard_compatible pairing tile idx).faceEquiv face
  have eq : across idx (pairing.label tile idx) pt = coords ⟨partner.val, partner.property.1⟩ := by
    apply Subtype.ext
    rw [across_val, Spec.Orientation.transition_face _ _ zero]
    rfl
  rw [eq, asPiece_coords, show asPiece pt = ⟨face.val, face.property.1⟩ from
    Subtype.ext (asPiece_val (collar_block mem zero.ge))]
  exact Seam.face (G := fun _ : Tiles => standard) tile idx face

theorem zero_read {rep : Reps Tiles} (mem : pt ∈ collar idx) (zero : pt.val idx = 0)
    (same : proj pairing tile pt = Quot.mk (Seam (standard_compatible pairing)) rep) :
    rep.1 = tile ∧ coords rep.2 = pt ∨
    rep.1 = pairing.mate tile idx ∧ coords rep.2 = across idx (pairing.label tile idx) pt := by
  have valid := collar_block mem zero.ge
  have unique : ∀ coord, (asPiece pt).val coord = 0 → coord = idx := by
    intro coord eq
    rw [asPiece_val valid] at eq
    exact by_contra fun ne => ((mem coord).2 ne).1.ne' eq
  have reg : regular (G := fun _ : Tiles => standard) ⟨tile, asPiece pt⟩ :=
    fun first last hf hl => (unique first hf).trans (unique last hl).symm
  rcases (regular_fiber (standard_compatible pairing) reg).mp same with rfl | step
  · exact .inl ⟨rfl, coords_asPiece valid⟩
  have eq := seam_unique _ reg step (zero_seam pairing tile mem zero)
  subst rep
  refine .inr ⟨rfl, coords_asPiece ?_⟩
  rw [across_val, Spec.Orientation.transition_face _ _ zero]
  exact ((standard_compatible pairing tile idx).faceEquiv ⟨pt.val, valid, zero⟩).property.1

end CFMP7.TopOrient
