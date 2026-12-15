import Lean_Code.Proofs.Cover.Truncated
import Lean_Code.Foundations.Geometry.ClosedSeam

/-! R2 §3 lines 378–385. Open neighborhoods specified in local barycentric
coordinates, with the center recoverable even under repeated incidences.
The comparisons are strict; a zero coordinate of a nearby point forces a
zero at the center, so all gluings through that point transport the center. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
open scoped Classical
abbrev Model := Piece standard

def Near (R : Finset ℝ) (x y : Model) : Prop :=
  ∀ i, (x.val i ≠ 0 → 0 < y.val i) ∧
    ∀ a ∈ R, a ≠ x.val i → |y.val i - x.val i| < |y.val i - a|

def Fits (R : Finset ℝ) (x : Model) : Prop := ∀ i, x.val i ∈ R

theorem near_self (R : Finset ℝ) (x : Model) : Near R x x := by
  intro i
  exact ⟨fun h => lt_of_le_of_ne (x.property.nonneg i) h.symm,fun a _ h => by
    rw [sub_self,abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr h.symm)⟩

theorem near_zero {R : Finset ℝ} {x y : Model} (h : Near R x y) (i : Idx)
    (hy : y.val i = 0) : x.val i = 0 :=
  by_contra fun hx => ((h i).1 hx).ne' hy

theorem near_unique {R : Finset ℝ} {x x' y : Model} (hx : Fits R x) (hx' : Fits R x')
    (h : Near R x y) (h' : Near R x' y) : x = x' := by
  apply Subtype.ext
  funext i
  by_contra ne
  exact lt_asymm ((h i).2 _ (hx' i) (Ne.symm ne)) ((h' i).2 _ (hx i) ne)

theorem near_open (R : Finset ℝ) (x : Model) : IsOpen {y | Near R x y} := by
  have hc (i : Idx) : Continuous (fun y : Model => y.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  simp only [Near,Set.setOf_forall,Set.setOf_and]
  refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hc i)
  · refine isOpen_biInter_finset fun a _ => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt ((hc i).sub continuous_const).abs ((hc i).sub continuous_const).abs

def moved (σ : Equiv.Perm Idx) (x : Model) : Model :=
  ⟨move σ x.val,(standard_block _).mpr ⟨fun _ => x.property.nonneg _,
    (mass_move _ _).trans x.property.total,fun _ => ((standard_block _).mp x.property).2.2 _⟩⟩

theorem near_moved {R : Finset ℝ} {x y : Model} (h : Near R x y) (σ : Equiv.Perm Idx) :
    Near R (moved σ x) (moved σ y) := fun i => h (σ.symm i)

theorem fits_moved {R : Finset ℝ} {x : Model} (h : Fits R x) (σ : Equiv.Perm Idx) :
    Fits R (moved σ x) := fun i => h (σ.symm i)

variable {T : Type} (P : Pairing T)
def base (t : T) (x : Model) : FixedCore P := point (standard_compatible P) t x

theorem base_move (t : T) (x : Model) (i : Idx) (hz : x.val i = 0) :
    base P t x = base P (P.mate t i) (moved (P.label t i) x) :=
  glued_pair (standard_compatible P) t i ⟨x.val,x.property,hz⟩

theorem base_fits (z : FixedCore P) :
    ∃ R : Finset ℝ, ∀ t x, base P t x = z → Fits R x := by
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep z
  let R := Finset.univ.image x.val
  have H : Fits R x := fun i => Finset.mem_image_of_mem x.val (Finset.mem_univ _)
  refine ⟨R,fun u y hy => ?_⟩
  obtain ⟨σ,he,_⟩ := specializes (standard_compatible P) t u x y hy.symm
  exact (show y = moved σ x from Subtype.ext he).symm ▸ fits_moved H σ

theorem base_open (V : Set (FixedCore P)) (h : ∀ t, IsOpen (base P t ⁻¹' V)) : IsOpen V := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  exact isOpen_sigma_iff.mpr h

end CFMPA.Cover.Charts
