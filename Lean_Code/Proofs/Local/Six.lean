import Lean_Code.Proofs.Local.Horosphere

/-! R2 introduction, line 58. All valences six. In addition to angle
closure we check the decorated cusp equations in the actual face labellings.
The same disjoint closed horoballs are carried to each other on every face.
Thus all Euclidean link triangles, including the scale on each edge,
match across the identifications. -/
noncomputable section
namespace CFMPA.Six
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Real Set

def horoball (i : Idx) : Set Vec := {x ∈ block | -1 ≤ lorentz (vertex i) (frame x)}

theorem positive_sum {x : Vec} (hx : x ∈ block) : 1/2 < ∑ j, x j := by
  have he := hx.2.1
  rw [product] at he
  have hu := Finset.sum_nonneg (s := Finset.univ) (f := x) (fun j _ => hx.1 j)
  have hn : 0 < ∑ j, x j * x j := by
    obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
      by_contra! h
      have hzero := Finset.sum_nonpos (s := Finset.univ) (f := x) fun j _ => h j
      have hpos := hx.2.2
      rw [time] at hpos
      exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hzero)
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
      ⟨j,Finset.mem_univ _,mul_pos hj hj⟩
  nlinarith

theorem horoballs_disjoint {i j : Idx} (hne : i ≠ j) : Disjoint (horoball i) (horoball j) := by
  rw [disjoint_left]
  intro x hx hy
  have h := hx.2
  have k := hy.2
  rw [vertex_product] at h k
  have le : x i + x j ≤ ∑ l, x l := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
      (f := x) (Finset.subset_univ _) (fun a _ _ => hx.1.1 a)
    simpa [hne] using H
  linarith [positive_sum hx.1]

theorem screen_bijective (i : Idx) : BijOn (screen i) (weights i) (horo i) := by
  refine ⟨fun _ hw => screen_mem i hw,?_,fun _ hx => horo_screen i hx⟩
  intro x hx y hy he
  funext j
  by_cases hj : j = i
  · subst j; exact hx.2.2.trans hy.2.2.symm
  have H := congrFun he j
  rw [screen,screen,offset_ne hj,offset_ne hj] at H
  linarith

theorem screen_edge {i j : Idx} (h : j ≠ i) {w : Vec} (hw : w ∈ weights i) :
    screen i w ∈ face j ↔ w j = 0 := by
  rw [face,mem_setOf_eq,and_iff_right (screen_mem _ hw).1,screen,offset_ne h]
  simp

theorem move_ball (σ : Equiv.Perm Idx) (i : Idx) (x : Vec) :
    move σ x ∈ horoball (σ i) ↔ x ∈ horoball i := by
  simp only [horoball,mem_setOf_eq,move_block,vertex,← move_unit,move_product]

def dihedral (s : Fin 6) : ℝ :=
  let v := Slot.order (Flags.pick s)
  arccos (-lorentz (normal (v 2)) (normal (v 3)))

theorem slot_angle (s : Fin 6) : dihedral s = 2 * π / 6 :=
  angle ((Slot.order_bijective _).injective.ne (by decide : (2 : Idx) ≠ 3))

variable {T : Type} [Fintype T] (P : Pairing T)

/-- Local geometric gluing equations for the regular ideal block. They are
independent of an orientation choice on the triangulated manifold. -/
structure DecoratedGluing : Prop where
  full : Function.Injective frame ∧ ∃ x ∈ block, ∀ i, 0 < x i
  rays : ∀ i, lorentz (vertex i) (vertex i) = 0 ∧ 0 < vertex i 0
  unit_normal : ∀ i, lorentz (normal i) (normal i) = 1
  outer : ∀ x ∈ block, ∀ i, lorentz (normal i) (frame x) ≤ 0 ∧
    (x ∈ face i ↔ lorentz (normal i) (frame x) = 0)
  angles : ∀ s, dihedral s = 2 * π / 6
  turns : ∀ e, (∑ s ∈ slots P e, dihedral s.2) = 2 * π
  match_faces : ∀ t i, let σ := P.label t i
    BijOn (move σ) (face i) (face (σ i)) ∧
    ∀ x y, lorentz (frame (move σ x)) (frame (move σ y)) = lorentz (frame x) (frame y)
  match_back : ∀ t i x, move (P.label (P.mate t i) (P.label t i i)) (move (P.label t i) x) = x
  cusps : ∀ i j, i ≠ j → Disjoint (horoball i) (horoball j)
  parameter : ∀ i, BijOn (screen i) (weights i) (horo i)
  on_side : ∀ i j, j ≠ i → ∀ w ∈ weights i, (screen i w ∈ face j ↔ w j = 0)
  distance : ∀ i, ∀ w ∈ weights i, ∀ v ∈ weights i,
    let d := frame (screen i w) - frame (screen i v)
    lorentz d d = (∑ j, (w j - v j)^2) / 4
  equal_sides : ∀ i j k, j ≠ i → k ≠ i → j ≠ k →
    let d := frame (screen i (unit j)) - frame (screen i (unit k))
    lorentz d d = 1/2
  decorations : ∀ t i j, let σ := P.label t i
    move σ (unit j) = unit (σ j) ∧
    (∀ x, move σ x ∈ horoball (σ j) ↔ x ∈ horoball j) ∧
    (∀ x, move σ x ∈ horo (σ j) ↔ x ∈ horo j) ∧
    ∀ w, move σ (screen j w) = screen (σ j) (move σ w)

theorem all_six (hd : ∀ e, degree P e = 6) : DecoratedGluing P := by
  refine ⟨⟨frame_injective,center⟩,ideal,fun i => by simp [normal_product],
    fun _ hx i => face_planes hx i,slot_angle,?_,fun _ _ => ⟨move_face _ _,move_product _⟩,
    ?_,fun _ _ h => horoballs_disjoint h,screen_bijective,
    fun _ _ h _ hw => screen_edge h hw,fun i _ hw _ hv => chord i hw hv,
    fun _ _ _ a b c => equilateral a b c,
    fun _ _ _ => ⟨move_unit _ _,move_ball _ _,move_horo _ _,move_screen _ _⟩⟩
  · intro e
    simp only [slot_angle,Finset.sum_const,nsmul_eq_mul,show (slots P e).card = 6 from hd e,Nat.cast_ofNat]
    ring
  intro t i x
  rw [P.invLabel]
  ext; simp [move]

end CFMPA.Six
