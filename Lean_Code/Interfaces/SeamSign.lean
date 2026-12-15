import Lean_Code.Interfaces.Germs

/-! Compare two local signs by crossing close to an edge midpoint through
the relative interior of the labelled face, where the old seam chart applies. -/
noncomputable section
namespace CFMPA.Review.Germs
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Set Topology Equiv
open scoped Classical
variable {T : Type} (P : Pairing T) {W : Set (FixedCore P)} (z : W) (O : Orientation W)
variable (t : T) (i : Idx)
local notation "s" => P.mate t i
local notation "g" => P.label t i
local notation "A" => across i g
local notation "F" => unfoldFace P t i
local notation "D" => zone i g

theorem seam_sign {x : Model} (hx : Block standard x.val)
    (hu : ∀ j, x.val j < 2/3) (hz : x.val i = 0)
    {u v : ℤˣ} (left : LocalSign P z O t x u)
    (right : LocalSign P z O s (A x) v) : v * Perm.sign g = -u := by
  obtain ⟨r,hr,lmem,lval⟩ := left
  obtain ⟨q,hq,rmem,rval⟩ := right
  let L := Metric.ball x r
  let R := Metric.ball (A x) q
  let d := L ∩ (A ⁻¹' R)
  have op : IsOpen d := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (A).continuous)
  obtain ⟨p,hp,reg,zero⟩ := approach hx hu i hz op
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hq⟩
  let dom := D ∩ d
  have opened : IsOpen dom := (zone_open _ _).inter op
  have sub : MapsTo F dom W := by
    intro y hy
    rcases le_total 0 (y.val i) with h | h
    · rw [unfoldFace_left _ _ _ h]
      exact lmem y hy.2.1 (collar_block hy.1.1 h)
    · rw [unfoldFace_right _ _ _ hy.1 h]
      exact rmem _ hy.2.2 (collar_block hy.1.2 (by rw [across_normal]; exact neg_nonneg.mpr h))
  have valid := chart_clip z ((seam_chart P t i).restrict opened inter_subset_left) sub
  obtain ⟨part,incl,conn,_,⟨a,ma,pos⟩,⟨b,mb,neg⟩⟩ :=
    crosses zero opened ⟨zone_face g reg zero,hp⟩
  have la := incl ma
  have rb := incl mb
  have plus : O.sign (clip z ∘ F) a = u := by
    have V := valid.restrict
      (opened.inter (isOpen_lt (continuous_const (y := 0)) (coord_cont i))) inter_subset_left
    have agree : EqOn (clip z ∘ F) (clip z ∘ proj P t) (dom ∩ {y | 0 < y.val i}) :=
      fun _ h => congrArg (clip z) (unfoldFace_left P t i h.2.le)
    exact (O.germ V agree ⟨la,pos⟩).trans
      (lval a ⟨collar_inside la.1.1 pos,la.2.1⟩)
  have minus : O.sign (clip z ∘ F) b = -(v * Perm.sign g) := by
    have V := valid.restrict
      (opened.inter (isOpen_lt (coord_cont i) (continuous_const (y := 0)))) inter_subset_left
    have agree : EqOn (clip z ∘ F) ((clip z ∘ proj P s) ∘ A) (dom ∩ {y | y.val i < 0}) :=
      fun _ h => congrArg (clip z) (unfoldFace_right P t i h.1.1 h.2.le)
    have mem : A b ∈ inside ∩ R :=
      ⟨collar_inside rb.1.2 (by rw [across_normal]; exact neg_pos.mpr neg),rb.2.2⟩
    have vc := chart_clip z ((inside_chart P s).restrict
      (inside_open.inter (show IsOpen R from Metric.isOpen_ball)) inter_subset_left)
      (fun _ h => rmem _ h.2 (inside_block h.1))
    rw [O.germ V agree ⟨rb,neg⟩, O.across_sign vc i g mem, rval _ mem]
  have H := O.component valid incl conn ma mb
  rw [plus,minus] at H
  rw [H,neg_neg]

end CFMPA.Review.Germs
#print axioms CFMPA.Review.Germs.seam_sign
