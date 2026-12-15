import Lean_Code.Proofs.Global.ModelHit

/-! Any collection of straightened pieces covering the quotient gives a
volume bound. Nondegenerate pieces are cut by the original lifted tiles.
An intersection can be counted only once on the source side. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology MeasureTheory
open CFMP7.Spec (V4 lorentz)
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}
  (M : Family.Weak.Model c d)

theorem model_bound [Fintype U] [Fintype T]
    (G : U → Std → wallRegion M.n) (hc : ∀ u, Continuous (G u))
    (ho : ∀ y, ∃ u x, M.π (G u x) = y)
    (hg : ∀ u, FullPiece M (G u) ∨ SmallPiece M (G u)) :
    (∑ t, Density.volume (A t)) ≤ Fintype.card U * Oct.v8 := by
  obtain ⟨S,hs⟩ := tiles_hit M G hc
  let V := {u // FullPiece M (G u)}
  choose a ha ham using fun u : V => u.property
  let J := V × ↥S
  let X (i : J) := step (a i.1).F (M.t i.2.val) (M.ord i.2.val)
  let piece (i : J) := part (a i.1).A (M.t i.2.val).A (X i)
  have he : Nonempty (Cover (fun u => (a u).A) A J) := by
    refine ⟨⟨Prod.fst,fun i => M.base i.2.val,piece,X,
      fun i => part_meas _ _ _,fun _ _ hp => hp.1,?_,?_,
      fun i => step_unit (ha i.1) _ _,fun _ _ hp => hp.2.1.ne',?_,?_⟩⟩
    · intro i p hp
      rw [← M.eq]
      exact hp.2.2.1
    · intro i
      rw [← M.eq]
      exact step_match (a i.1).gram _ _
    · intro u
      apply Eventually.of_forall
      rintro p ⟨i,j⟩ ⟨k,l⟩ (rfl : i = u) (rfl : k = i) hp hq
      suffices hh : j.val = l.val by rw [Subtype.ext hh]
      by_contra hn
      obtain ⟨v,hv,he⟩ := part_ray _ _ _ hp
      obtain ⟨w,hw,hf⟩ := part_ray _ _ _ hq
      exact M.sep _ _ hn _ _ hv hw (he.trans hf.symm)
    · intro t
      filter_upwards [good_hits M G S hs ho hg t] with p hp
      obtain ⟨u,j,x,z,he,hj,hz,hpos⟩ := hp
      obtain ⟨b,hb⟩ := ham u x
      exact ⟨(u,j),hj,step_hit M.hn (a u) _ _ b z hpos (hb.trans he.symm) hz.symm⟩
  have hh : Fintype.card V ≤ Fintype.card U :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact (bound he.some).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) oct_pos.le)

end CFMPA.Density.Transport
