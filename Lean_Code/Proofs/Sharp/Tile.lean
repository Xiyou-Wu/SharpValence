import Lean_Code.Proofs.Sharp.Branch
import Lean_Code.Proofs.Descent.Actual
import Lean_Code.Foundations.Geometry.SlotWidth

/-! R2 §7. Exact correspondence between short lifted turns and the signed
dihedrals on an actual lifted tile. The last theorem uses an independently
constructed geometric development and the full turn around each edge.
The algebra applies to the actual edge fibers, including repeated slots. -/
noncomputable section
namespace CFMPA.Sharp
open scoped Classical
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Real

variable {T W : Type} {P : Pairing T} {d : Spec.Edge P → ℝ} {n : W → V4}

private theorem slot_ij (A : Realization.Gram) (i j : Idx) (ne : i ≠ j) :
    edge A i j = Frame.slots A (Glue.index i j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact edge_swap _ _ _ | exact (ne rfl).elim

theorem slot_read {A : Realization.Gram} {X : Spec.Edge P → ℝ}
    (hp : ∀ e, 1 < X e) (t : T)
    (h : ∀ i, Frame.slots A i = X (read P (t,i))) (a : Equiv.Perm Idx) :
    Frame.Edge.width A a = dihedral P X (t,Glue.index (a 0) (a 1)) := by
  rw [← Frame.Orbit.width_dihedral hp]
  let B := gramOf (edgeMap P) X hp t
  have H (i j : Idx) (ne : i ≠ j) : edge A i j = edge B i j := by
    rw [slot_ij A i j ne,h]
    exact (edge_gramOf (edgeMap P) X hp t ne).symm
  let width (C : Realization.Gram) := Gram.angle (edge C (a 0) (a 1))
    (edge C (a 0) (a 2)) (edge C (a 0) (a 3)) (edge C (a 1) (a 2))
    (edge C (a 1) (a 3)) (edge C (a 2) (a 3))
  change width A = width B
  unfold width
  congr 1 <;> apply H <;> exact a.injective.ne (by decide)

def cornerTurn (q : Tile n) (a : Equiv.Perm Idx) (ω : ℝ) : Prop :=
  BranchLift (n (q.label (a 0))) (n (q.label (a 1)))
    (n (q.label (a 2))) (n (q.label (a 3))) ω

def tileDet (q : Tile n) (a : Equiv.Perm Idx) :=
  Ball.det4 (n (q.label (a 0))) (n (q.label (a 1)))
    (n (q.label (a 2))) (n (q.label (a 3)))

theorem tile_signed {q : Tile n} {a : Equiv.Perm Idx} {ω : ℝ}
    (h : cornerTurn q a ω) (hω : |ω| < π) :
    |ω| = Frame.Edge.width q.A a ∧ ω = if 0 < tileDet q a then -|ω| else |ω| := by
  have unit (i) : lorentz (n (q.label (a i))) (n (q.label (a i))) = 1 :=
    (q.product _ _).trans (q.A.diag _)
  have sep (i j : Idx) (ne : i ≠ j) :
      1 < -lorentz (n (q.label (a i))) (n (q.label (a j))) := by
    rw [q.product]
    exact edge_gt_one _ (a.injective.ne ne)
  have H := branch_formula h hω (unit 2) (unit 3) (sep 0 1 (by decide))
    (sep 0 2 (by decide)) (sep 0 3 (by decide)) (sep 1 2 (by decide)) (sep 1 3 (by decide))
  simp only [q.product] at H
  exact H

theorem tile_det_nonzero (q : Tile n) (a : Equiv.Perm Idx) (ho : Ordinary q.A) :
    tileDet q a ≠ 0 := by
  have unit (i) : lorentz (n (q.label (a i))) (n (q.label (a i))) = 1 :=
    (q.product _ _).trans (q.A.diag _)
  have H := Ball.det_pair _ _ _ _ (unit 0) (unit 1) (unit 2) (unit 3)
  simp only [q.product] at H
  have h : 0 < (tileDet q a)^2 := H ▸ (Frame.reordered ho a)
  exact fun e => by rw [e] at h; norm_num at h

theorem tile_positive {q : Tile n} {a : Equiv.Perm Idx} {ω : ℝ}
    (h : cornerTurn q a ω) (hω : |ω| < π) (ho : Ordinary q.A) (hs : tileDet q a < 0) :
    ω ∈ Set.Ioo 0 π ∧ ω = Frame.Edge.width q.A a := by
  obtain ⟨he,hf⟩ := tile_signed h hω
  rw [if_neg hs.not_gt,he] at hf
  exact ⟨hf.symm ▸ Frame.Edge.width_mem ho a,hf⟩

/-- A separate formulation that makes no sign assumption at any tetrahedron.
The orientation is forced by equality of the two totals at each edge. -/
theorem signed_sum_positive [Fintype T] {ι : SlotAt T → Type}
    {N : ∀ s, ι s → V4} {q : ∀ s, Tile (N s)}
    {a : SlotAt T → Equiv.Perm Idx} {ω : SlotAt T → ℝ}
    (g : Geometry P d)
    (hs : ∀ s i, Frame.slots (q s).A i = cosh (d (read P (s.1,i))))
    (hi : ∀ s, Glue.index (a s 0) (a s 1) = s.2)
    (hb : ∀ s, cornerTurn (q s) (a s) (ω s))
    (hω : ∀ s, |ω s| < π)
    (hr : ∀ e, ∑ s ∈ slots P e, ω s = 2*π) :
    ∀ s, 0 < ω s ∧ ω s = dihedral P (cosh ∘ d) s ∧ tileDet (q s) (a s) ≤ 0 := by
  obtain ⟨_,h,_⟩ := g
  have he (s) : |ω s| = dihedral P (cosh ∘ d) s := by
    rw [(tile_signed (hb s) (hω s)).1,slot_read h.pos _ (hs s),hi]
  intro s
  have m : s ∈ slots P (read P s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have H := (Finset.sum_eq_sum_iff_of_le
    (s := slots P (read P s)) (f := ω) (g := dihedral P (cosh ∘ d))
    (fun t _ => (le_abs_self _).trans_eq (he t))).mp
      ((hr _).trans (h.turns _).symm) s m
  have pos := H.symm ▸ (h.angles s).1
  refine ⟨pos,H,?_⟩
  by_contra! hn
  have hx := (tile_signed (hb s) (hω s)).2
  rw [if_pos hn,abs_of_pos pos] at hx
  linarith

end CFMPA.Sharp
