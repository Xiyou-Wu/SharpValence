import Lean_Code.Foundations.Geometry.DevelopLabels

noncomputable section
namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component Filter Frame.Develop
open Realization (Idx)
open scoped Classical Topology

variable {T : Type} {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)}
  (g : Growing r) {b : T}

theorem across_label (j : Members Q b) (i : Idx) :
    ∃ (k : Members Q b) (σ : Equiv.Perm Idx),
      k.val = ((restricted Q).mate (j.val,r.σ ((Component.mark Q).label j.val) i)).1 ∧
      ∀ l, l ≠ i → label r k (σ l) = label r j l := by
  let ρ := r.σ ((Component.mark Q).label j.val)
  let f : Face (Sheet Q) := (j.val,ρ i)
  let k : Members Q b := ⟨((restricted Q).mate f).1,(idx_cross f).trans j.property⟩
  let σ := (ρ.trans (Glue.transport (restricted Q) f)).trans
    (r.σ ((Component.mark Q).label k.val)).symm
  refine ⟨k,σ,rfl,fun l ne => Subtype.ext ?_⟩
  change vertexOf _ k.val (r.σ _ (σ l)) = vertexOf _ j.val (ρ l)
  simp only [σ,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (Quot.sound (AtFace.face f (ρ l) (ρ.injective.ne ne))).symm

theorem seen (j : Members Q b) : ∀ᶠ n in atTop, j.val ∈ (g.w n b).seen := by
  have H := g.eventually_seen j.val
  rw [j.property] at H
  exact H

include g in
theorem paired (j : Members Q b) (i : Idx) :
    ∃ (k : Members Q b) (σ : Equiv.Perm Idx), j ≠ k ∧
      ∀ l, l ≠ i → label r k (σ l) = label r j l := by
  obtain ⟨k,σ,hk,H⟩ := across_label (r := r) j i
  refine ⟨k,σ,?_,H⟩
  obtain ⟨n,hj,hl⟩ := ((g.seen j).and (g.seen k)).exists
  let f := (j.val,r.σ ((Component.mark Q).label j.val) i)
  have he : k.val = ((restricted Q).mate f).1 := hk
  rw [he] at hl
  intro eq
  apply (g.w n b).different (f := f) hj hl
  rw [← he,← eq]

theorem member_connected (r : Relabel P (Glue.pairing Q)) (root : Members Q b)
    (D : Members Q b → Prop) (hd : D root)
    (step : ∀ j k, D j → Adjacent (label r) j k → D k) (v : Members Q b) : D v := by
  have hp : Gallery (restricted Q) root.val v.val := by
    apply connected_over
    have e : Gallery.anchor Q root.val.val.1 = Gallery.anchor Q v.val.val.1 :=
      root.property.trans v.property.symm
    exact (Gallery.anchored Q root.val.val.1).symm.trans (e.symm ▸ Gallery.anchored Q v.val.val.1)
  suffices ∀ w, Gallery (restricted Q) root.val w → ∃ j : Members Q b, j.val = w ∧ D j by
    obtain ⟨j,hj,h⟩ := this _ hp
    exact (show j = v from Subtype.ext hj) ▸ h
  intro w hw
  induction hw with
  | start => exact ⟨root,rfl,hd⟩
  | @step u _ i ih =>
    obtain ⟨j,rfl,hj⟩ := ih
    obtain ⟨l,rfl⟩ := (r.σ ((Component.mark Q).label j.val)).surjective i
    obtain ⟨k,σ,hk,H⟩ := across_label (r := r) j l
    refine ⟨k,hk,step _ _ hj ?_⟩
    have hh : ∀ i : Fin 4, ∃ a b, a ≠ i ∧ b ≠ i ∧ a ≠ b := by decide
    obtain ⟨x,y,hx,hy,hxy⟩ := hh l
    exact ⟨σ x,σ y,σ.injective.ne hxy,⟨x,(H x hx).symm⟩,⟨y,(H y hy).symm⟩⟩

end CFMP7.Combinatorics.Growing
