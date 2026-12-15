import Lean_Code.Proofs.Family.LiftUnique

/-! R2 §12. Apply the fixed-core chart criterion to the actual covering. -/
noncomputable section
namespace CFMPA.Family.Lift
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Descent CFMPA.Cover.Charts
variable {T : Type} {P : Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q)) {b : T}

theorem compatible {j k : Members Q b} {x y : Model}
    (e : base (Actual.lifted r b) j x = base (Actual.lifted r b) k y) :
    base P (Actual.base j) x = base P (Actual.base k) y := by
  refine seam_property (standard_compatible (Actual.lifted r b))
    (fun s => base P (Actual.base j) x = base P (Actual.base s.1) s.2)
    ?_ e rfl
  intro s u h
  cases h with
  | face t f z =>
    intro he
    have H := base_move P (Actual.base t) (⟨z.val,z.property.1⟩ : Model) f z.property.2
    rw [← Actual.next_base r] at H
    exact he.trans H

theorem transfer {J : Type} (R : Pairing J) (j k : J) (x y z : Model) (S : Finset ℝ)
    (e : base R j y = base R k z) (h : Near S x y) :
    ∃ a, base R k a = base R j x ∧ Near S a z := by
  obtain ⟨σ,hz,hs⟩ := specializes (standard_compatible R) j k y z e
  obtain ⟨a,ha,he⟩ := hs x (fun i hi => near_zero h i hi)
  have he' : a = moved σ x := Subtype.ext ha
  have hz' : z = moved σ y := Subtype.ext hz
  exact ⟨a,he.symm,by rw [he',hz']; exact near_moved h σ⟩

def system [Fintype T] (b : T) : System P (Members Q b) (FixedCore (Actual.lifted r b)) where
  label := Actual.base
  chart := base (Actual.lifted r b)
  surj w := by
    obtain ⟨⟨j,y⟩,rfl⟩ := Quot.exists_rep w
    exact ⟨j,y,rfl⟩
  open_iff W := ⟨fun h j => h.preimage
    (continuous_quot_mk.comp (continuous_sigmaMk (i := j))),base_open _ _⟩
  compatible _ _ _ _ := compatible r
  transfer := transfer _
  mate j i := ⟨Actual.next r j i,Actual.next_base r j i,fun x h =>
    (base_move (Actual.lifted r b) j x i h).symm⟩
  unique j k x he h y := congrArg (fun l => base (Actual.lifted r b) l y) (unique r j k x he h)

variable [Fintype T]
theorem cover (h : Function.Surjective (Actual.base (Q := Q) (b := b)))
    {A : T → Realization.Gram} (c : Compatible P A)
    {B : Members Q b → Realization.Gram} (d : Compatible (Actual.lifted r b) B)
    (he : ∀ j, B j = A (Actual.base j)) :
    ∃ p : Glued d → Glued c, IsCoveringMap p ∧ Function.Surjective p ∧
      ∀ j (x : Piece (B j)) (y : Piece (A (Actual.base j))), x.val = y.val →
        p (point d j x) = point c (Actual.base j) y := by
  let S := system r b
  let f := fixedCoreHomeomorph d
  let g := fixedCoreHomeomorph c
  refine ⟨g.symm ∘ S.p ∘ f, ((S.covering h).comp_homeomorph f).homeomorph_comp g.symm,
    g.symm.surjective.comp ((S.onto h).comp f.surjective),?_⟩
  intro j x y e
  apply g.injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  change S.p (S.chart j (blockHomeomorph (B j) standard x)) =
    base P (Actual.base j) (blockHomeomorph (A (Actual.base j)) standard y)
  rw [S.project]
  apply congrArg (base P (Actual.base j))
  apply Subtype.ext
  change changeBlock (B j) standard x.val = changeBlock (A (Actual.base j)) standard y.val
  rw [e,he]

end CFMPA.Family.Lift
