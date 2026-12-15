import Lean_Code.Proofs.Descent.Morphism

/-! A chart on the base of an orientable cell cover.
The orbit is traversed on the cover, but every vector, chart, and quotient
point in the belt is taken in the original tetrahedra. This is the
nonorientable variant of CFMP7.Geometry.ClosedAtlas. -/
noncomputable section
namespace CFMPA.Descent.Projection
open CFMP7 CFMP7.Flags CFMP7.Links CFMP7.Combinatorics CFMP7.Realization
  CFMP7.Hyperbolic CFMP7.Frame CFMP7.Frame.Orbit
open scoped Classical
variable {T U : Type} [Fintype T] [Fintype U]
  {P : Realization.Pairing T} {R : Realization.Pairing U}
  {Q : Flags.Pairing U} {X : Spec.Edge P → ℝ}
  (f : Projection R P) (r : Relabel R (Glue.pairing Q)) (z : Flag U)

omit [Fintype U] in
theorem walk_read (n : ℕ) :
    Spec.read R (r.symm.slot (position (atStep Q z n))) = root r z := by
  apply r.equiv.injective
  apply (Oriented.equiv Q).injective
  rw [← root_edge r z]
  exact (root_edge r (atStep Q z n)).symm.trans
    (walk_constant B (G Q) (Flags.edge Q) (edge_connected Q).b (edge_connected Q).g z n)

theorem pullback {A : T → Realization.Gram} (c : Compatible P A) :
    Compatible R (A ∘ f.base) := by
  intro t i
  simp only [Function.comp_apply, f.mate, f.label]
  exact c _ _

theorem width_sum (s : Spec.Closed P X) :
    (∑ i : Fin (Spec.degree R (root r z)),
      Edge.width (gramOf (Spec.edgeMap P) X s.pos (f.base (atStep Q z i).1.1))
        (order r (atStep Q z i))) = 2 * Real.pi := by
  have H := (r.ring _ z (root_edge r z) (fun u => Spec.dihedral P X (f.slot u))).2.2
  rw [← s.turns (f.edge (root r z)), ← f.sum, H, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [width_dihedral]
  exact congrArg (Spec.dihedral P X) (congrArg f.slot (position_eq r (atStep Q z i))).symm

theorem projected_edge (s : Spec.Closed P X)
    (u : Piece (gramOf (Spec.edgeMap P) X s.pos (f.base z.1.1)))
    (hu : Edge.axis (order r z) u.val) :
    CFMP7.Descent.Round (gramOf_compatible (Spec.edgeMap P) X s.pos)
      (Spec.point _ (f.base z.1.1) u) := by
  let A := gramOf (Spec.edgeMap P) X s.pos
  let c := gramOf_compatible (Spec.edgeMap P) X s.pos
  let k := Spec.degree R (root r z)
  let t (i : Fin k) := f.base (atStep Q z i).1.1
  let τ (i : Fin k) := order r (atStep Q z i)
  let x (i : Fin k) : Body (A (t i)) (s.ordinary (t i)) :=
    ⟨⟨_,along_block r z (f.pullback c) hu u.property i⟩⟩
  have lab (i j : Fin k) (h : Edge.Follows i j) (l : Idx) :
      τ j l = P.label (t i) (τ i 2) (τ i (Equiv.swap 2 3 l)) := by
    unfold τ t
    rw [← returns r z h, ← f.label]
    exact labels r (atStep Q z i) l
  have ax (i : Fin k) : Edge.axis (τ i) (x i).pt.val := along_axis r z hu i
  have b : Edge.Belt c s.ordinary t τ x := by
    refine ⟨ax,?_,?_,fun i j h => lab i j h 0,fun i j h => lab i j h 1,
      fun i j h => lab i j h 2,fun i j h => lab i j h 3,?_,f.width_sum r z s⟩
    · intro i j h
      have e : (x i).pt.val = (x j).pt.val := congrArg (fun w : Pieces A => w.2.val) h
      have he := index_of_axis (x i).pt.property (ax i)
        (show Edge.axis (τ j) (x i).pt.val by rw [e]; exact ax j)
      have hp : position (atStep Q z i) = position (atStep Q z j) := by
        apply r.slotsEquiv.symm.injective
        change r.symm.slot _ = r.symm.slot _
        apply f.faithful ((walk_read r z i).trans (walk_read r z j).symm)
        rw [position_eq,position_eq]
        exact Prod.ext (congrArg Sigma.fst h) he
      have ep := (r.ring _ z (root_edge r z) (fun _ => 0)).1
      exact Fin.ext (walk_inj Q z (Finset.mem_range.mpr (i.isLt.trans_eq ep))
        (Finset.mem_range.mpr (j.isLt.trans_eq ep)) hp)
    · intro i j h
      unfold t
      rw [← f.mate]
      exact congrArg f.base ((Orbit.mate r _).trans
        (congrArg (fun w : Flag U => w.1.1) (returns r z h)))
    · intro i j h
      unfold t
      rw [← f.label]
      change along r z u.val j = _
      have e : along r z u.val j = along r z u.val (i.val+1) := by
        unfold along
        rw [returns r z h]
      exact e.trans (along_move r z hu i)
  let i : Fin k := ⟨0,Spec.degree_pos R _⟩
  have he : (x i).pt = u := by
    apply Subtype.ext
    funext l
    change u.val (order r z ((order r z).symm l)) = u.val l
    rw [Equiv.apply_symm_apply]
  have H : CFMP7.Descent.Round c (Spec.point c (t i) (x i).pt) := b.ball_chart i
  exact (congrArg (fun a : Piece (A (f.base z.1.1)) =>
    CFMP7.Descent.Round c (Spec.point c (f.base z.1.1) a)) he).mp H

include f in
theorem atlas [Nonempty T] (o : Spec.Orientable R) (s : Spec.Closed P X) :
    Spec.Atlas (gramOf_compatible (Spec.edgeMap P) X s.pos) := by
  let c := gramOf_compatible (Spec.edgeMap P) X s.pos
  apply CFMP7.Descent.atlas_of_round c s.ordinary
  intro y
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep y
  by_cases h : regular (⟨t,x⟩ : Pieces (gramOf (Spec.edgeMap P) X s.pos))
  · exact Frame.regular_round c s.ordinary t x h
  unfold regular at h
  push Not at h
  obtain ⟨i,j,hi,hj,ne⟩ := h
  obtain ⟨v,rfl⟩ := f.surj t
  obtain ⟨Q,σ,hσ⟩ := o
  let r : Relabel R (Glue.pairing Q) := ⟨σ,hσ⟩
  have H : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 3, vertex (back (b,k)) = a := by decide
  obtain ⟨k,hk⟩ := H _ _ ((σ v).injective.ne ne)
  let z : Flag U := ((v,σ v j),k)
  apply f.projected_edge r z s x
  change x.val ((σ v).symm (vertex (back (σ v j,k)))) = 0 ∧
    x.val ((σ v).symm (σ v j)) = 0
  rw [hk,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨hi,hj⟩

end CFMPA.Descent.Projection
