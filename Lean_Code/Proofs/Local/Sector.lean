import Lean_Code.Proofs.Cover.Spoke
import Lean_Code.Foundations.Geometry.SlotWidth
import Mathlib.Analysis.Real.Pi.Bounds

/-! R2 Lemma nine. Work with labelled frames, even when several spokes
have the same quotient label. A frame w has central edge 01 and crosses
the face 013. Its two outgoing spokes are 03 and 13. -/
noncomputable section
namespace CFMPA.Nine
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover CFMPA.Cover.Ring
open Equiv Real Set

def SectorBound : Prop := ∀ b c d e f : ℝ, b ∈ Icc 1 2 → c ∈ Icc 1 2 →
    d ∈ Icc 1 2 → e ∈ Icc 1 2 → f ∈ Icc 1 2 →
    Gram.angle 2 b c d e f ≤ 85/100 →
    (2-b)+(2-c)+(2-d)+(2-e)+(f-1) ≤ 19*(Gram.angle 2 b c d e f - 6796/10000)

def SpokeBound : Prop := ∀ a b c d e f : ℝ, a ∈ Icc (188/100) 2 →
    b ∈ Icc 1 2 → c ∈ Icc 1 2 → d ∈ Icc 1 2 → e ∈ Icc 1 2 → f ∈ Icc 1 2 →
    6796/10000 - 34/100*(2-a) ≤ Gram.angle a b c d e f ∧
    (b=2 → 955/1000 - 6/10*(2-a) - 3/10*((2-f)+(e-1)) ≤ Gram.angle a b c d e f)

variable {T : Type} (P : Pairing T) (X : Edge P → ℝ)

def x (w : Frame T) (i j : Idx) : ℝ :=
  X ((edgeMap P).read w.1 (w.2 i) (w.2 j))

theorem xsym (w : Frame T) (i j : Idx) : x P X w i j = x P X w j i :=
  congrArg X ((edgeMap P).symm _ _ _)

theorem angle_frame (hp : ∀ e, 1 < X e) (w : Frame T) :
    dihedral P X (pos w) = Gram.angle (x P X w 0 1) (x P X w 0 2) (x P X w 0 3)
      (x P X w 1 2) (x P X w 1 3) (x P X w 2 3) := by
  let G := gramOf (edgeMap P) X hp w.1
  have he (i j : Idx) (h : i ≠ j) : edge G (w.2 i) (w.2 j) = x P X w i j :=
    edge_gramOf _ _ _ _ (w.2.injective.ne h)
  refine (CFMP7.Frame.Orbit.width_dihedral hp w.1 w.2).symm.trans ?_
  change Gram.angle (edge G (w.2 0) (w.2 1)) (edge G (w.2 0) (w.2 2))
    (edge G (w.2 0) (w.2 3)) (edge G (w.2 1) (w.2 2)) (edge G (w.2 1) (w.2 3))
    (edge G (w.2 2) (w.2 3)) = _
  rw [he 0 1 (by decide),he 0 2 (by decide),he 0 3 (by decide),
      he 1 2 (by decide),he 1 3 (by decide),he 2 3 (by decide)]

def spoke (w : Frame T) : Frame T := (w.1,w.2 * swap 1 3)
def rev (w : Frame T) : Frame T := (w.1,w.2 * swap 0 1)

theorem walk_spoke (w : Frame T) : walkFace P (spoke w) = spoke (walkFace P w) := by
  simp [walkFace,spoke,swap_apply_of_ne_of_ne,mul_assoc]

theorem walk_rev (w : Frame T) : walkFace P (rev w) = rev (walkFace P w) := by
  simp [walkFace,rev,swap_apply_of_ne_of_ne,mul_assoc]

theorem root_walk (w : Frame T) : root P (walkFace P w) = root P w :=
  ((edgeMap P).across w.1 (w.2 2) (w.2 0) (w.2 1) (w.2.injective.ne (by decide))
    (w.2.injective.ne (by decide)) (w.2.injective.ne (by decide))).symm

theorem root_rev (w : Frame T) : root P (rev w) = root P w := by
  simp only [root,pos,down,onSheet,rev,Perm.mul_apply,swap_apply_left,swap_apply_right]
  rw [Glue.index_symm]

theorem root_step (w : Frame T) : root P (step P w) = root P w := by
  rw [step,root,pos,onSheet_flip]
  exact root_walk P w

theorem angle_spoke (hp : ∀ e, 1 < X e) (w : Frame T) :
    dihedral P X (pos (spoke w)) = Gram.angle (x P X w 0 3) (x P X w 0 1) (x P X w 0 2)
      (x P X w 1 3) (x P X w 2 3) (x P X w 1 2) := by
  rw [angle_frame P X hp]
  change Gram.angle (x P X w 0 3) (x P X w 0 2) (x P X w 0 1)
    (x P X w 3 2) (x P X w 3 1) (x P X w 2 1) = _
  rw [xsym P X w 3 2,xsym P X w 3 1,xsym P X w 2 1,Gram.angle_swap_opp]

/-- Half of the penalty of a spoke is charged to each side. -/
def cost (w : Frame T) :=
  18/10 * (2-x P X w 0 3) + 3/10 * ((2-x P X w 1 2)+(x P X w 2 3-1))

def outgoing (w : Frame T) := cost P X w + cost P X (rev w)

theorem total_cost (h : SectorBound) (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (w : Frame T) (hw : X (root P w) = 2) (hs : dihedral P X (pos w) ≤ 85/100) :
    outgoing P X w + outgoing P X (flip w) ≤
      21/10 * 19 * (dihedral P X (pos w) - 6796/10000) := by
  have hc : x P X w 0 1 = 2 := hw
  have hb (i j) : x P X w i j ∈ Icc 1 2 := ⟨(hp _).le,hu _⟩
  rw [angle_frame P X hp, hc] at hs ⊢
  have hh := h _ _ _ _ _ (hb 0 2) (hb 0 3) (hb 1 2) (hb 1 3) (hb 2 3) hs
  change (18/10*(2-x P X w 0 3)+3/10*((2-x P X w 1 2)+(x P X w 2 3-1)) +
    (18/10*(2-x P X w 1 3)+3/10*((2-x P X w 0 2)+(x P X w 2 3-1)))) +
    (18/10*(2-x P X w 0 2)+3/10*((2-x P X w 1 3)+(x P X w 3 2-1)) +
    (18/10*(2-x P X w 1 2)+3/10*((2-x P X w 0 3)+(x P X w 3 2-1)))) ≤ _
  rw [xsym P X w 3 2]
  linarith only [hh,(hb 2 3).1]

variable [Fintype T]

theorem lower (h : SpokeBound) (hp : ∀ e, 1 < X e) (hu : ∀ e, X e ≤ 2)
    (e : Edge P) (he : 188/100 ≤ X e) (s) (hs : s ∈ slots P e) :
    6796/10000 - 34/100*(2-X e) ≤ dihedral P X s := by
  classical
  have hs' : read P s = e := (Finset.mem_filter.mp hs).2
  have hg (j) : localSix P X s j ∈ Icc 1 2 := ⟨(hp _).le,hu _⟩
  have h0 : localSix P X s 0 = X e := by
    have H : ∀ j, Slot.perm (Flags.pick j) 0 = j := by decide
    rw [localSix,H,Prod.mk.eta,hs']
  unfold dihedral
  dsimp only
  rw [h0]
  exact (h _ _ _ _ _ _ ⟨he, hu e⟩ (hg 1) (hg 2) (hg 3) (hg 4) (hg 5)).1

end CFMPA.Nine
