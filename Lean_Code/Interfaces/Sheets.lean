import Lean_Code.Interfaces.Free
import Lean_Code.Proofs.Descent.Connected
import Mathlib.Topology.Homotopy.Lifting

/-! Lift each closed truncated block of an arbitrary competing
triangulation, even one whose own edge degrees have no lower bound. -/
noncomputable section
namespace CFMPA.Review
open CFMP7 CFMP7.Realization CFMP7.Kernel Topology Equiv Set
open CFMPA.Cover CFMPA.Review.Branch CFMPA.Descent.PathMetric
open scoped unitInterval Classical
variable {U T : Type} (R : Pairing U) {Y : Type} [TopologicalSpace Y]

abbrev BlockPoint := Piece standard

def vertex : BlockPoint := ⟨corner standard 0 1,(corner_mem _ (by decide : (0:Idx) ≠ 1)).1⟩

def shrinkBlock (q : I × BlockPoint) : BlockPoint :=
  ⟨(1-q.1.val) • vertex.val + q.1.val • q.2.val,
    block_convex _ vertex.property q.2.property (sub_nonneg.mpr q.1.property.2)
      q.1.property.1 (sub_add_cancel _ _)⟩

theorem shrinkBlock_zero (x : BlockPoint) : shrinkBlock (0,x) = vertex :=
  Subtype.ext (by simp [shrinkBlock])

theorem shrinkBlock_one (x : BlockPoint) : shrinkBlock (1,x) = x :=
  Subtype.ext (by simp [shrinkBlock])

theorem shrinkBlock_cont : Continuous shrinkBlock :=
  ((continuous_const.sub continuous_fst.subtype_val).smul continuous_const |>.add
    (continuous_fst.subtype_val.smul continuous_snd.subtype_val)).subtype_mk _

abbrev pt (t : U) (x : BlockPoint) := Spec.point (standard_compatible R) t x

structure Sheets (p : Y → FixedCore R) where
  cover : IsCoveringMap p
  lift : U → Bool → BlockPoint → Y
  cont : ∀ t b, Continuous (lift t b)
  proj : ∀ t b x, p (lift t b x) = pt R t x
  inj : ∀ t x, Function.Injective (fun b => lift t b x)
  all : ∀ t x y, p y = pt R t x → ∃ b, lift t b x = y

theorem liftBlock {p : Y → FixedCore R} (cover : IsCoveringMap p)
    (surj : Function.Surjective p) (t : U) :
    ∃ g : BlockPoint → Y, Continuous g ∧ ∀ x, p (g x) = pt R t x := by
  obtain ⟨y,hy⟩ := surj (pt R t vertex)
  have hc : Continuous (pt R t) := continuous_quot_mk.comp continuous_sigmaMk
  let G : C(I × BlockPoint,FixedCore R) := ⟨pt R t ∘ shrinkBlock,hc.comp shrinkBlock_cont⟩
  let c := ContinuousMap.const BlockPoint y
  have H (x) : G (0,x) = p (c x) := (congrArg (pt R t) (shrinkBlock_zero x)).trans hy.symm
  let g := cover.liftHomotopy G c H
  refine ⟨fun x => g (1,x),g.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro x
  exact (congrFun (cover.liftHomotopy_lifts G c H) (1,x)).trans
    (congrArg (pt R t) (shrinkBlock_one x))

variable (P : Pairing T) [Fintype T]

theorem hasSheets (hr : NoReturn P) (h : FixedCore P ≃ₜ FixedCore R) :
    Nonempty (Sheets R (h ∘ erase P)) := by
  have cov := (isCovering P hr).homeomorph_comp h
  choose g cg hg using liftBlock R cov (h.surjective.comp (erase_surj P))
  let G (t : U) (b : Bool) (x : BlockPoint) := if b then turn P (g t x) else g t x
  refine ⟨⟨cov,G,?_,?_,?_,?_⟩⟩
  · intro t b
    cases b
    · exact cg t
    · exact (turn_cont P).comp (cg t)
  · intro t b x
    cases b
    · exact hg t x
    · change h (erase P (turn P (g t x))) = _
      rw [erase_turn]
      exact hg t x
  · intro t x b a
    cases b <;> cases a
    · exact fun _ => rfl
    · exact fun e => (turn_free P hr _ e.symm).elim
    · exact fun e => (turn_free P hr _ e).elim
    · exact fun _ => rfl
  · intro t x y eq
    have e : erase P (g t x) = erase P y := h.injective ((hg t x).trans eq.symm)
    rcases (fiber_iff P _ _).mp e with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩

end CFMPA.Review
#print axioms CFMPA.Review.hasSheets
