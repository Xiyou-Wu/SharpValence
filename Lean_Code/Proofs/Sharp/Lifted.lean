import Lean_Code.Proofs.Sharp.Tile

/-! Every actual lifted cell in the CFMP7 development carries a nonempty
choice of positive ordered branches over every slot. The signs in this
file use the time-first coordinates and the outer normal convention
of CFMP7.Winding.axis_det. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual
variable {W : Type} {n : W → V4}

private theorem det_swap (u v x y : V4) : Ball.det4 u v y x = -Ball.det4 u v x y := by
  let M := Matrix.of ![u,v,x,y]
  have e : Matrix.of ![u,v,y,x] = M.submatrix (Equiv.swap 2 3) id := by
    ext i j
    fin_cases i <;> rfl
  unfold Ball.det4
  rw [e,Matrix.det_permute,Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  simp [M]

theorem positive_order (q : Tile n) (ho : Ordinary q.A) (i : Fin 6) :
    ∃ a : Equiv.Perm Idx, Glue.index (a 0) (a 1) = i ∧ tileDet q a < 0 := by
  let a := Equiv.ofBijective _ (Slot.order_bijective (Flags.pick i))
  have hi : Glue.index (a 0) (a 1) = i :=
    (by decide : ∀ j, Glue.index (Slot.order (Flags.pick j) 0) (Slot.order (Flags.pick j) 1) = j) i
  rcases lt_or_gt_of_ne (tile_det_nonzero q a ho) with h|h
  · exact ⟨a,hi,h⟩
  let b := (Equiv.swap (2:Idx) 3).trans a
  have H : tileDet q b = -tileDet q a := det_swap _ _ _ _
  exact ⟨b,hi,H.trans_lt (neg_neg_of_pos h)⟩

theorem canonical_turn (hn : WallNormals n) (q : Tile n) (ho : Ordinary q.A)
    (a : Equiv.Perm Idx) (hs : tileDet q a < 0) :
    cornerTurn q a (Frame.Edge.width q.A a) := by
  let z (i : Idx) := n (q.label (a i))
  have h (i j : Idx) (ne : i ≠ j) : 1 < -lorentz (z i) (z j) := by
    unfold z
    rw [q.product]
    exact edge_gt_one _ (a.injective.ne ne)
  obtain ⟨M,hd,hi,ha,ht⟩ := axial_frame (hn.1 _) (hn.1 _) (h 0 1 (by decide))
    (hn.2 _ _ (q.inj.ne (a.injective.ne (by decide)))).2
  let v (i) := M.mulVec (z i)
  have unit (i) : lorentz (v i) (v i) = 1 := (hi _ _).trans (hn.1 _)
  have ne (i) (hi0 : 0 ≠ i) (hi1 : 1 ≠ i) : rayOf (v i) ≠ 0 := by
    have H := ha.face (unit i)
    simp only [hi] at H
    intro e
    have h1 : v i 1 = 0 := congrArg Complex.re e
    have h2 : v i 2 = 0 := congrArg Complex.im e
    have hh := Gram.face_pos (h 0 1 (by decide)).le (h 0 i hi0).le (h 1 i hi1).le
    unfold v at h1 h2 H
    simp only [hi] at H
    rw [H,h1,h2] at hh
    norm_num at hh
  have H : cornerTurn q a (Ball.turn (v 2) (v 3)) := ⟨M,hd,hi,ha,ht,
    Ball.turn_coe (ne 2 (by decide) (by decide)) (ne 3 (by decide) (by decide))⟩
  have hv : 1 < -lorentz (v 0) (v 1) := by unfold v; rw [hi]; exact h 0 1 (by decide)
  have he : |Ball.turn (v 2) (v 3)| = Frame.Edge.width q.A a := by
    have HH := ha.turn_abs hv (unit 2) (unit 3)
    unfold v z at HH
    simp only [hi,q.product] at HH
    exact HH
  exact (tile_positive H (he.trans_lt (Frame.Edge.width_mem ho a).2) ho hs).2 ▸ H

variable {T : Type} [Fintype T] [Nonempty T] {P : Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q))

theorem lifted_turns (seven : Seven P) :
    ∃ d : Spec.Edge P → ℝ, Geometry P d ∧ ∀ b, Nonempty (Members Q b) →
      ∃ (n : ↥(Labels r b) → V4) (q : Members Q b → Tile n)
        (hn : WallNormals n) (sp : Descent.Development.Shares (lifted r b) q),
        (∀ j, (q j).label = label r j) ∧ (∀ j, Ordinary (q j).A) ∧
        SeparateTiles q ∧ LocallyFinite (fun j => Set.range ((q j).point hn)) ∧
        (∃ h : Glued (Descent.Development.compatible sp) ≃ₜ wallRegion n,
          ∀ j x, (h (point (Descent.Development.compatible sp) j x)).val = (q j).point hn x) ∧
        ∀ j i, ∃ a : Equiv.Perm Idx, Glue.index (a 0) (a 1) = i ∧ tileDet (q j) a < 0 ∧
          ∀ ω : ℝ, (cornerTurn (q j) a ω ∧ |ω| < π) ↔
            ω = dihedral P (cosh ∘ d) (base j,i) := by
  obtain ⟨d,g,hd⟩ := actual_finite r seven
  refine ⟨d,g,fun b hb => ?_⟩
  obtain ⟨n,q,hn,sp,hl,hr,ho,hsep,_,hf,hh,hp,_⟩ := hd b hb
  refine ⟨n,q,hn,sp,hl,ho,hsep,hf,⟨hh,hp⟩,fun j i => ?_⟩
  obtain ⟨a,hi,h⟩ := positive_order (q j) (ho j) i
  obtain ⟨_,closed,_⟩ := g
  have e := slot_read closed.pos _ (hr j) a
  rw [hi] at e
  refine ⟨a,hi,h,fun ω => ⟨fun hω => (tile_positive hω.1 hω.2 (ho j) h).2.trans e,?_⟩⟩
  rintro rfl
  rw [← e]
  have H := Frame.Edge.width_mem (ho j) a
  exact ⟨canonical_turn hn _ (ho j) a h,by rw [abs_of_pos H.1]; exact H.2⟩

end CFMPA.Sharp
