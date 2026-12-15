import Lean_Code.Proofs.Quant.Project

/-! Midpoint projection of walks in the actual lifted complex. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual
open scoped unitInterval Classical
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def ProjectedTurn (t : J → Tile n) (j : J) (perm : Equiv.Perm Idx) (width : ℝ) : Prop :=
  let a := (t j).label (perm 0)
  let b := (t j).label (perm 1)
  let c := (t j).label (perm 2)
  let d := (t j).label (perm 3)
  Nonempty (Poles n a b) ∧
  ∀ p : Poles n a b,
    (∃ γ : Path (p.z c) (p.z d), p.Walk t c d γ) ∧
    ∀ γ : Path (p.z c) (p.z d), p.Walk t c d γ →
      (∀ u, γ u ≠ 0) ∧ Sharp.cornerTurn (t j) perm (variation γ) ∧
      variation γ = (p.z d / p.z c).arg ∧
      |variation γ| = width ∧ |variation γ| < 21331/6800 ∧
      variation γ = if 0 < Sharp.tileDet (t j) perm then -width else width

theorem BoundAt.projected_turn {j : J} {perm : Equiv.Perm Idx} {width : ℝ}
    (h : BoundAt t j perm width) : ProjectedTurn t j perm width := by
  obtain ⟨g,hp,all⟩ := h
  have f := initial_face t j perm
  refine ⟨hp,fun p => ⟨p.projected g f ((t j).inj.ne (perm.injective.ne (by decide))),
    fun γ hγ => ?_⟩⟩
  obtain ⟨hne,eq,_⟩ := p.complete g f hγ
  obtain ⟨⟨η,he⟩,bound⟩ := all p _ (p.radius_pos g.hn)
  have hl := (bound η he).2
  have same : variation γ = variation η := eq.trans hl.2.1.symm
  exact ⟨hne,same.symm ▸ hl⟩

theorem projected_turn [Fintype T] [Nonempty T] (P : Pairing T) (h : Review.NoReturn P)
    (seven : Seven P) {L : Spec.Edge P → ℝ} (g : Geometry P L) :
    ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n),
        (∀ cell, (t cell).label = label r cell) ∧
        (∀ cell i, Frame.slots (t cell).A i = cosh (L (read P ((base cell).1,i)))) ∧
        ∀ j perm, ProjectedTurn t j perm
          (dihedral P (cosh ∘ L) ((base j).1,Glue.index (perm 0) (perm 1))) := by
  obtain ⟨Q,r,dev⟩ := actual_omega P h seven g
  refine ⟨Q,r,fun b hb => ?_⟩
  obtain ⟨n,t,labels,reads,all⟩ := dev b hb
  exact ⟨n,t,labels,reads,fun j perm => (all j perm).projected_turn⟩

end CFMPA.Quant.Axis
