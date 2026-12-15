import Lean_Code.Foundations.Geometry.OrbitLabels
import Lean_Code.Foundations.Geometry.SlotWidth
import Lean_Code.Foundations.Geometry.EdgeBall
import Lean_Code.Foundations.Descent.RoundDef

noncomputable section
namespace CFMP7.Frame.Orbit
open Flags Links Combinatorics Realization Hyperbolic
open scoped Classical
variable {T : Type} {P : Realization.Pairing T} {Q : Flags.Pairing T}
  {X : Spec.Edge P → ℝ} (r : Relabel P (Glue.pairing Q)) (z : Flag T)

def atStep (Q : Flags.Pairing T) (z : Flag T) (n : ℕ) := walk B (G Q) z n

def along (x : Vec) (n : ℕ) : Vec :=
  fun i => x (order r z ((order r (atStep Q z n)).symm i))

theorem along_axis {x : Vec} (hx : Edge.axis (order r z) x) (n : ℕ) :
    Edge.axis (order r (atStep Q z n)) (along r z x n) := by
  simp only [Edge.axis,along,Equiv.symm_apply_apply]
  exact hx

theorem along_move {x : Vec} (hx : Edge.axis (order r z) x) (n : ℕ) :
    let w := atStep Q z n
    along r z x (n+1) = move (P.label w.1.1 (order r w 2)) (along r z x n) := by
  intro w
  funext i
  obtain ⟨k,rfl⟩ := (order r (atStep Q z (n+1))).surjective i
  unfold move along
  rw [Equiv.symm_apply_apply]
  change x (order r z k) =
    x (order r z ((order r w).symm ((P.label _ _).symm (order r (G Q (B w)) k))))
  rw [labels,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  fin_cases k <;> first | rfl | exact hx.1.trans hx.2.symm | exact hx.2.trans hx.1.symm

theorem along_block {A : T → Realization.Gram} (c : Compatible P A)
    {x : Vec} (hx : Edge.axis (order r z) x) (hb : Block (A z.1.1) x) (n : ℕ) :
    Block (A (atStep Q z n).1.1) (along r z x n) := by
  induction n with
  | zero =>
    have e : along r z x 0 = x := by
      funext i
      change x (order r z ((order r z).symm i)) = x i
      rw [Equiv.apply_symm_apply]
    rw [e]; exact hb
  | succ n ih =>
    let w := atStep Q z n
    let a : Realization.Face (A w.1.1) (order r w 2) :=
      ⟨_,ih,(along_axis r z hx n).1⟩
    rw [along_move r z hx n]
    change Block (A (G Q (B w)).1.1) _
    rw [← mate r w]
    exact ((c w.1.1 (order r w 2)).faceEquiv a).property.1

def rootSlot := r.symm.slot (position z)
def root := Spec.read P (rootSlot r z)

theorem root_edge : Flags.edge Q z = Oriented.equiv Q (r.equiv (root r z)) := by
  change _ = Flags.edge Q (mark (r.slot (r.symm.slot (position z))))
  rw [show r.slot (r.symm.slot (position z)) = _ from r.symm.slot_left (position z)]
  rcases mark_position z with h|h
  · rw [h]
  · rw [h,(edge_connected Q).b]

variable [Fintype T]

theorem total (s : Spec.Closed P X) :
    (∑ i : Fin (Spec.degree P (root r z)),
      Edge.width (gramOf (Spec.edgeMap P) X s.pos (atStep Q z i).1.1)
        (order r (atStep Q z i))) = 2 * Real.pi := by
  have H := (r.ring _ z (root_edge r z) (Spec.dihedral P X)).2.2
  rw [← s.turns (root r z),H,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [width_dihedral]
  exact congrArg (Spec.dihedral P X) (position_eq r (atStep Q z i)).symm

theorem returns {i j : Fin (Spec.degree P (root r z))} (h : Edge.Follows i j) :
    atStep Q z (i.val+1) = atStep Q z j := by
  rcases h with h | ⟨h,h'⟩
  · rw [h]
  rw [h,h']
  exact (r.ring _ z (root_edge r z) (fun _ => 0)).2.1

theorem index_of_axis {A : Realization.Gram} {x : Vec} {a b : Equiv.Perm Idx}
    (hx : Block A x) (ha : Edge.axis a x) (hb : Edge.axis b x) :
    Glue.index (a 0) (a 1) = Glue.index (b 0) (b 1) := by
  have H (i : Idx) (hi : i ≠ 2) (hj : i ≠ 3) : a i = b 0 ∨ a i = b 1 := by
    have ne : x (a i) ≠ 0 := by
      rw [Ne,Edge.axis_zeros hx ha]
      simp [hi,hj]
    obtain ⟨j,h⟩ := b.surjective (a i)
    rw [← h] at ne ⊢
    fin_cases j
    · exact .inl rfl
    · exact .inr rfl
    · exact (ne hb.1).elim
    · exact (ne hb.2).elim
  have hn := a.injective.ne (by decide : (0 : Idx) ≠ 1)
  rcases H 0 (by decide) (by decide) with h|h <;>
    rcases H 1 (by decide) (by decide) with g|g <;> rw [h,g] at hn ⊢
  · exact (hn rfl).elim
  · exact Glue.index_symm _ _
  · exact (hn rfl).elim

end CFMP7.Frame.Orbit
