import Lean_Code.Proofs.Quant.Leg
import Lean_Code.Proofs.Sharp.Tile

/-! Any finite sequence of nested detours across developed triangles.
The real turn is computed by continuous lifts along the resulting path.
Concatenations through a repeated vertex may be parenthesized arbitrarily
as dictated by the binary tree of edge replacements. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped unitInterval
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

inductive Drawn (t : J → Tile n) (a b : W) (z : W → ℂ) :
    ∀ c d, Path (z c) (z d) → Prop
  | start {c d} {γ : Path (z c) (z d)} (f : FaceAt t a b c d d) (h : Leg γ) :
      Drawn t a b z c d γ
  | split {c w d} {γ : Path (z c) (z w)} {η : Path (z w) (z d)}
      (f : FaceAt t a b c w d)
      (l : Drawn t a b z c w γ) (r : Drawn t a b z w d η) :
      Drawn t a b z c d (γ.trans η)

def center (p : Poles n a b) (s : W → ℝ) (c : W) := (s c : ℂ)*p.ray c

variable (g : Tiled t a b) (p : Poles n a b) {s : W → ℝ} (hs : ∀ i, 0 < s i)
include g hs

theorem face_triangle {e : W} (f : FaceAt t a b c d e) :
    Triangle (center p s c) (center p s d) (center p s e) := by
  have h : Triangle (p.ray c) (p.ray d) (p.ray e) :=
    fun _ _ _ => no_pole g p f
  exact h.scaled (hs c) (hs d) (hs e)

theorem drawn_exists (f : FaceAt t a b c d d) :
    ∃ γ, Drawn t a b (center p s) c d γ := by
  have ht := face_triangle g p hs f
  obtain ⟨γ,h⟩ := leg_exists ht.left ht.middle
  exact ⟨γ,.start f h⟩

theorem realized {γ : Path (center p s c) (center p s d)}
    (h : Drawn t a b (center p s) c d γ) :
    (∀ u, γ u ≠ 0) ∧ variation γ = (center p s d/center p s c).arg ∧ |variation γ| < π := by
  induction h with
  | start f h =>
    have ht := face_triangle g p hs f
    obtain ⟨hn,he⟩ := h.realized ht
    exact ⟨hn,he,he.symm ▸ ht.arg_short⟩
  | @split c w d γ η f _ _ hl hr =>
    have ht := face_triangle g p hs f
    have he := (variation_trans γ η hl.1 hr.1).trans
      ((congrArg₂ (·+·) hl.2.1 hr.2.1).trans ht.cocycle)
    have h' : FaceAt t a b c d d := by
      obtain ⟨hc,_,hd,k,hm,_,hl⟩ := f
      exact ⟨hc,hd,hd,k,hm,hl,hl⟩
    exact ⟨trans_ne _ _ hl.1 hr.1,he,he.symm ▸ (face_triangle g p hs h').arg_short⟩

theorem branch {γ : Path (center p s c) (center p s d)}
    (h : Drawn t a b (center p s) c d γ) :
    Sharp.BranchLift (n a) (n b) (n c) (n d) (variation γ) :=
  Sharp.branch_of_path p.det p.iso p.aligned p.time γ.continuous
    (realized g p hs h).1 (hs c) (hs d) γ.source γ.target

omit g hs in
theorem initial_face (t : J → Tile n) (j : J) (perm : Equiv.Perm Idx) :
    FaceAt t ((t j).label (perm 0)) ((t j).label (perm 1))
      ((t j).label (perm 2)) ((t j).label (perm 3)) ((t j).label (perm 3)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,j,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩ <;>
    exact (t j).inj.ne (perm.injective.ne (by decide))

omit g in
theorem corner (j : J) (perm : Equiv.Perm Idx)
    (g : Tiled t ((t j).label (perm 0)) ((t j).label (perm 1)))
    (p : Poles n ((t j).label (perm 0)) ((t j).label (perm 1)))
    {γ : Path (center p s ((t j).label (perm 2))) (center p s ((t j).label (perm 3)))}
    (h : Drawn t ((t j).label (perm 0)) ((t j).label (perm 1)) (center p s) ((t j).label (perm 2)) ((t j).label (perm 3)) γ) :
    |variation γ| = Frame.Edge.width (t j).A perm ∧
    variation γ = if 0 < Sharp.tileDet (t j) perm then -|variation γ| else |variation γ| :=
  Sharp.tile_signed (branch g p hs h) (realized g p hs h).2.2

end CFMPA.Quant.Axis
