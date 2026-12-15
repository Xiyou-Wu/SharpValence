import Lean_Code.Foundations.Assembly.Original
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! R2, lines 54, 64–66, 212–219, 1820–1839. The length vector, ordinary
blocks, isometries, marking and metric all use one and the same gluing. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization

variable {T : Type} [Fintype T] (P : Pairing T)

def Geometry (L : Spec.Edge P → ℝ) : Prop :=
  (∀ e, 0 < L e) ∧
  ∃ h : Closed P (Real.cosh ∘ L),
    let p := gramOf_compatible (edgeMap P) _ h.pos
    Marked p ∧ Atlas p

def Equations (L : Spec.Edge P → ℝ) : Prop :=
  (∀ e, 0 < L e) ∧
    ∀ e, ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s = 2 * Real.pi

theorem geometry_equations {L : Spec.Edge P → ℝ} (g : Geometry P L) : Equations P L := by
  obtain ⟨hl, h, _⟩ := g
  exact ⟨hl,h.turns⟩

theorem length_coordinates {X : Spec.Edge P → ℝ} (hx : ∀ e, 1 < X e) :
    ∃ L : Spec.Edge P → ℝ, (∀ e, 0 < L e) ∧ Real.cosh ∘ L = X := by
  refine ⟨fun e => Real.log (X e + Real.sqrt (X e ^ 2 - 1)), fun e =>
    Real.log_pos ((hx e).trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))), ?_⟩
  funext e
  have he := hx e
  have h : (X e + Real.sqrt (X e ^ 2 - 1))⁻¹ = X e - Real.sqrt (X e ^ 2 - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_two_sub_pow_two, Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ he.le)), sub_sub_cancel]
  have hp : 0 < X e := zero_lt_one.trans he
  rw [Function.comp_apply, Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity), h]
  ring

theorem realized_iff_geometry : Realized P ↔ ∃ L, Geometry P L := by
  constructor
  · rintro ⟨X,h,hm⟩
    obtain ⟨L,hl,rfl⟩ := length_coordinates P h.pos
    exact ⟨L,hl,h,hm⟩
  · rintro ⟨L,_,h,hm⟩
    exact ⟨_,h,hm⟩

theorem orientable_exists [Nonempty T] (o : Orientable P) (d : Seven P) :
    ∃ L, Geometry P L :=
  (realized_iff_geometry P).mp (CFMP7.marked_full T P o d)

theorem measured {L : Spec.Edge P → ℝ} (h : Closed P (Real.cosh ∘ L))
    (t : T) (i j : Idx) (ne : i ≠ j) :
    let B := gramOf (edgeMap P) (Real.cosh ∘ L) h.pos t
    distCosh B (corner B i j) (corner B j i) =
      Real.cosh (L (read P (t, Glue.index i j))) :=
  common_length (edgeMap P) (Real.cosh ∘ L) h.pos t ne

end CFMPA
