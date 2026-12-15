import Lean_Code.Proofs.Cover.RawJoin
import Lean_Code.Proofs.Global.BentTurn

/-! R2 turn:lift with the original topological marking, every
finite detour plan and arbitrary choices inside all truncation disks. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMPA.Cover.Truncated CFMP7 CFMP7.Spec CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMP7.Descent.Rigidity CFMPA.Descent.Marking
open CFMPA.Quant.Axis Set Function Topology Filter
open scoped unitInterval Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} (w : Tower Q)

open CFMP7.Winding
variable {w} {n : V → V4} {J : Type} {t : J → Tile n} {q : w.names ≃ V}
    {e : w.body ≃ₜ wallRegion n} {B : ℝ} {a b u v : V} {m l : ℕ}


def StableAt (w : Tower Q) (q : w.names ≃ V) (e : w.body ≃ₜ wallRegion n)
    (p : Poles n a b) (hn : WallNormals n) (o : H) (m : ℕ) (u v : V) :=
  (∃ R, w.Reps q m R) ∧ (∃ r, (w.labeling q).Legal m 0 u v r) ∧
  ∀ R, w.Reps q m R → ∀ r, (w.labeling q).Legal m 0 u v r →
    (∃ γ : Path (p.z u) (p.z v), w.Original q e p hn o m R r u v true true γ) ∧
    ∀ γ : Path (p.z u) (p.z v), w.Original q e p hn o m R r u v true true γ →
      (∀ i, γ i ≠ 0) ∧ variation γ = (p.z v / p.z u).arg ∧ |variation γ| < Real.pi

theorem Mounted.turn (M : w.Mounted q e t B) (g : Tiled t a b)
    {β : ℝ} (hb : 1 < β) (gap : ∀ j i k, i ≠ k → β ≤ Realization.edge (t j).A i k)
    (hB : 1 ≤ B) (p : Poles n a b) {o : H} (ho : p.Inside o)
    (h₁ : a ∈ (w.labeling q).level 0) (h₂ : b ∈ (w.labeling q).level 0) :
    ∀ᶠ l in atTop, ∀ u v, (w.labeling q).atRim 0 u v → Off a b u → Off a b v →
      w.StableAt q e p g.hn o (l+1) u v := by
  let A := w.labeling q
  filter_upwards [raw_clear q e p g.hn ho,
    p.bent_turns g ho hb gap hB (A.oldTiles t) (A.seen (t := t))] with l clear all
  intro u v rim hu hv
  refine ⟨disk_reps _ _ _,A.legal_exists (Nat.zero_le _) rim,fun R hR r hr =>
    ⟨original_exists M p g.hn ho h₁ h₂ hR clear hr hu hv true true,fun γ hγ => ?_⟩⟩
  have H := hγ.raw M p g.hn ho h₁ h₂ hr hu hv
  refine all ?_ (H.viewed M p g.hn h₁ h₂ hr hu hv)
  obtain ⟨x,y,h,rfl,rfl⟩ := rim
  obtain ⟨_,⟨_,_,_,c,hc,⟨hx,hy⟩,_⟩,_⟩ := h
  obtain ⟨j,hj⟩ := M.mark 0 ⟨c,hc⟩
  exact ⟨hu,hv,hv,j,hj _ hx,hj _ hy,hj _ hy⟩

theorem StableAt.compare {p : Poles n a b} {hn : WallNormals n} {o o' : H}
    (h : w.StableAt q e p hn o m u v) (h' : w.StableAt q e p hn o' l u v)
    {R S r s} (hR : w.Reps q m R) (hS : w.Reps q l S)
    (hr : (w.labeling q).Legal m 0 u v r) (hs : (w.labeling q).Legal l 0 u v s)
    {γ η : Path (p.z u) (p.z v)} (hγ : w.Original q e p hn o m R r u v true true γ)
    (hη : w.Original q e p hn o' l S s u v true true η) :
    variation γ = variation η ∧ ∃ F : I × I → ℂ, Continuous F ∧ (∀ i, F i ≠ 0) ∧
      (∀ i, F (0,i) = γ i) ∧ (∀ i, F (1,i) = η i) ∧
      (∀ i, F (i,0) = p.z u) ∧ ∀ i, F (i,1) = p.z v := by
  obtain ⟨nz,hg,_⟩ := (h.2.2 R hR r hr).2 _ hγ
  obtain ⟨nz',hk,_⟩ := (h'.2.2 S hS s hs).2 _ hη
  exact ⟨hg.trans hk.symm,Poles.punctured nz nz' (hg.trans hk.symm)⟩

end CFMPA.Quant.Physical.Tower

