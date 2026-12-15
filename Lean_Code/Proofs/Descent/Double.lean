import Lean_Code.Proofs.Descent.ProjectedAtlas
import Lean_Code.Proofs.Cover.Fiber

/-! Descend the symmetric solution through the canonical orientation cover.
The quotient exists as a function exactly when both lifts have equal coshes.
The atlas is constructed directly on the marked quotient downstairs. -/
noncomputable section
namespace CFMPA.Descent
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Cover

variable {T : Type} [Fintype T] (P : Pairing T)

/-- The no-reversal condition makes the orientation cover unbranched at edges. -/
def projection (h : NoFlip P) : Projection (Q P) P where
  base := Prod.fst
  surj t := ⟨(t,1),rfl⟩
  mate := mate_fst P
  label := Cover.label P
  edge := proj P
  reads := proj_read P
  faithful := down_inj P h
  degree := degree_eq P h

/-- Switching sheets is a pairing automorphism. -/
def exchange (h : NoFlip P) : Projection (Q P) (Q P) where
  base u := (u.1,-u.2)
  surj u := ⟨(u.1,-u.2), by simp⟩
  mate u i := by simp [Q,neg_mul]
  label _ _ := rfl
  edge := deck P
  reads := deck_read P
  faithful := by
    intro s w _ e
    exact (swap_twice s).symm.trans ((congrArg swapSheet e).trans (swap_twice w))
  degree e := by
    rw [degree_eq P h,degree_eq P h (deck P e),proj_deck]

omit [Fintype T] in
theorem factor_iff (Y : Spec.Edge (Q P) → ℝ) :
    (∃ X : Spec.Edge P → ℝ, X ∘ proj P = Y) ↔ Y ∘ deck P = Y := by
  constructor
  · rintro ⟨X,rfl⟩
    funext e
    exact congrArg X (proj_deck P e)
  · intro inv
    let l := fun e => Classical.choose (proj_surjective P e)
    have hl (e) : proj P (l e) = e := Classical.choose_spec (proj_surjective P e)
    refine ⟨Y ∘ l, ?_⟩
    funext e
    change Y (l (proj P e)) = Y e
    rcases (proj_eq P).mp (hl (proj P e)).symm with he | he
    · exact congrArg Y he.symm
    · exact (congrArg Y he.symm).trans (congrFun inv e)

theorem descend (h : NoFlip P) {Y : Spec.Edge (Q P) → ℝ}
    (s : Closed (Q P) Y) (inv : Y ∘ deck P = Y) :
    ∃ X : Spec.Edge P → ℝ, X ∘ proj P = Y ∧ Closed P X := by
  obtain ⟨X,rfl⟩ := (factor_iff P Y).mpr inv
  exact ⟨X,rfl,((projection P h).closed_iff (X := X)).mp s⟩

theorem atlas [Nonempty T] (h : NoFlip P) {X : Spec.Edge P → ℝ}
    (s : Closed P X) : Atlas (gramOf_compatible (edgeMap P) X s.pos) :=
  (projection P h).atlas (orientable P) s

theorem realized_of_invariant [Nonempty T] (h : NoFlip P) {Y : Spec.Edge (Q P) → ℝ}
    (s : Closed (Q P) Y) (inv : Y ∘ deck P = Y) : Realized P := by
  obtain ⟨X,_,c⟩ := descend P h s inv
  exact ⟨X,c,marked_pieces _,atlas P h c⟩

theorem deck_closed (h : NoFlip P) {Y : Spec.Edge (Q P) → ℝ}
    (s : Closed (Q P) Y) : Closed (Q P) (Y ∘ deck P) :=
  ((exchange P h).closed_iff (X := Y)).mpr s

theorem unique_down (h : NoFlip P)
    (unique : ∀ {X Y}, Closed (Q P) X → Closed (Q P) Y → X = Y)
    {X Y} (s : Closed P X) (t : Closed P Y) : X = Y := by
  let f := projection P h
  have H := unique ((f.closed_iff (X := X)).mpr s) ((f.closed_iff (X := Y)).mpr t)
  funext e
  obtain ⟨d,rfl⟩ := f.edge_surj e
  exact congrFun H d

end CFMPA.Descent
