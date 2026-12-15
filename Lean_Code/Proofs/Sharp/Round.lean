import Lean_Code.Foundations.Geometry.ClosedAtlas
import Lean_Code.Proofs.Sharp.LocalTurn

/-! Localized versions of CFMP7.Frame.Orbit.total and edge_round. Each
point gets its own compatible data. These data are glued only as topological
spaces via Kernel.fixedCoreHomeomorph, never as a complete geometric metric. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Frame.Orbit CFMP7.Frame
open Flags Links Combinatorics Realization Hyperbolic
open scoped Classical
section
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
  {X : Spec.Edge P → ℝ} (r : Relabel P (Glue.pairing Q)) (z : Flag T)

private theorem sum_width (hp : ∀ i, 1 < X i) (s : TurnsAt P (root r z) X hp) :
    (∑ i : Fin (Spec.degree P (root r z)),
      Edge.width (gramOf (Spec.edgeMap P) X hp (atStep Q z i).1.1)
        (order r (atStep Q z i))) = 2 * Real.pi := by
  have H := (r.ring _ z (root_edge r z) (Spec.dihedral P X)).2.2
  rw [← s.2,H,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [width_dihedral]
  exact congrArg (Spec.dihedral P X) (position_eq r (atStep Q z i)).symm

private theorem edge_chart (hp : ∀ i, 1 < X i) (s : TurnsAt P (root r z) X hp)
    (u : Piece (gramOf (Spec.edgeMap P) X hp z.1.1))
    (hu : Edge.axis (order r z) u.val) :
    Descent.Round (gramOf_compatible (Spec.edgeMap P) X hp)
      (Spec.point _ z.1.1 u) := by
  let A := gramOf (Spec.edgeMap P) X hp
  let c := gramOf_compatible (Spec.edgeMap P) X hp
  let k := Spec.degree P (root r z)
  let t (i : Fin k) := (atStep Q z i).1.1
  let τ (i : Fin k) := order r (atStep Q z i)
  let x (i : Fin k) : Body (A (t i)) (s.1 (t i)) :=
    ⟨⟨_,along_block r z c hu u.property i⟩⟩
  have lab (i j : Fin k) (h : Edge.Follows i j) (l : Idx) :
      τ j l = P.label (t i) (τ i 2) (τ i (Equiv.swap 2 3 l)) := by
    unfold τ
    rw [← returns r z h]
    exact labels r (atStep Q z i) l
  have ax (i : Fin k) : Edge.axis (τ i) (x i).pt.val := along_axis r z hu i
  have b : Edge.Belt c s.1 t τ x := by
    refine ⟨ax,?_,?_,fun i j h => lab i j h 0,fun i j h => lab i j h 1,
      fun i j h => lab i j h 2,fun i j h => lab i j h 3,?_,sum_width r z hp s⟩
    · intro i j h
      have e : (x i).pt.val = (x j).pt.val := congrArg (fun w : Pieces A => w.2.val) h
      have he := index_of_axis (x i).pt.property (ax i)
        (show Edge.axis (τ j) (x i).pt.val by rw [e]; exact ax j)
      have hp : position (atStep Q z i) = position (atStep Q z j) := by
        apply r.slotsEquiv.symm.injective
        change r.symm.slot _ = r.symm.slot _
        rw [position_eq,position_eq]
        exact Prod.ext (congrArg Sigma.fst h) he
      have ep := (r.ring _ z (root_edge r z) (fun _ => 0)).1
      exact Fin.ext (walk_inj Q z (Finset.mem_range.mpr (i.isLt.trans_eq ep))
        (Finset.mem_range.mpr (j.isLt.trans_eq ep)) hp)
    · intro i j h
      exact (mate r _).trans (congrArg (fun w : Flag T => w.1.1) (returns r z h))
    · intro i j h
      change along r z u.val j = _
      have e : along r z u.val j = along r z u.val (i.val+1) := by
        unfold along
        rw [returns r z h]
      exact e.trans (along_move r z hu i)
  let i : Fin k := ⟨0,Spec.degree_pos P _⟩
  have he : (x i).pt = u := by
    apply Subtype.ext
    funext l
    change u.val (order r z ((order r z).symm l)) = u.val l
    rw [Equiv.apply_symm_apply]
  have H : Descent.Round c (Spec.point c (t i) (x i).pt) := b.ball_chart i
  exact (congrArg (fun a : Piece (A z.1.1) => Descent.Round c (Spec.point c z.1.1 a)) he).mp H

end

open CFMP7.Spec CFMP7.Kernel
variable {T : Type} [Fintype T] {P : Realization.Pairing T}

theorem round_at (o : Orientable P) (hs : SeparateSix P) (h6 : ∀ e, 6 ≤ degree P e)
    (y : FixedCore P) : ∃ (A : T → Realization.Gram) (c : Compatible P A),
    (∀ t, Ordinary (A t)) ∧ Descent.Round c ((fixedCoreHomeomorph c).symm y) := by
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep y
  by_cases h : regular (⟨t,x⟩ : Pieces (fun _ => standard))
  · let c := standard_compatible P
    have H (s : T) : Ordinary ((fun _ : T => standard) s) := by
      norm_num [Ordinary,Realization.edge,standard,Gram.delta, show (0 : Idx) ≠ 1 by decide, show (0 : Idx) ≠ 2 by decide, show (0 : Idx) ≠ 3 by decide, show (1 : Idx) ≠ 2 by decide, show (1 : Idx) ≠ 3 by decide, show (2 : Idx) ≠ 3 by decide]
    refine ⟨_,c,H,?_⟩
    let u := blockHomeomorph standard standard x
    have hu : regular (⟨t,u⟩ : Pieces (fun _ => standard)) := by
      intro i j hi hj
      exact h i j ((change_zero_iff standard x.property).mp hi)
        ((change_zero_iff standard x.property).mp hj)
    exact Frame.regular_round c H t u hu
  unfold regular at h
  push Not at h
  obtain ⟨i,j,hi,hj,ne⟩ := h
  obtain ⟨Q,σ,hσ⟩ := o
  let r : Relabel P (Glue.pairing Q) := ⟨σ,hσ⟩
  have H : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 3, vertex (back (b,k)) = a := by decide
  obtain ⟨k,hk⟩ := H _ _ ((σ t).injective.ne ne)
  let z : Flag T := ((t,σ t j),k)
  obtain ⟨X,hp,s⟩ := single_turn hs (root r z) (h6 _)
  let A := gramOf (edgeMap P) X hp
  let c := gramOf_compatible (edgeMap P) X hp
  let u := blockHomeomorph standard (A t) x
  refine ⟨A,c,s.1,edge_chart r z hp s u ?_⟩
  change u.val ((σ t).symm (vertex (back (σ t j,k)))) = 0 ∧
    u.val ((σ t).symm (σ t j)) = 0
  rw [hk,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨change_zero _ x.property hi,change_zero _ x.property hj⟩

end CFMPA.Sharp
