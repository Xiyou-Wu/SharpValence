import Lean_Code.Proofs.Family.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! R2 §11. The actual quotient has exactly two classes. Fibres count
local occurrences before gluing, including repeated occurrences. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec
variable {n : ℕ} (w : Word n)

def readAt (i : ZMod n) : Read (Edge (pairing w)) := fun t j => read (pairing w) ((i,t),j)

theorem vertex_ne : ∀ b k r, vertex b k r ≠ miss b k := by decide
theorem vertex_inj : ∀ b k r s, r ≠ s → vertex b k r ≠ vertex b k s := by decide
theorem vertex_surj : ∀ b k v, v ≠ miss b k → ∃ r, vertex b k r = v := by decide

theorem read_across (i : ZMod n) (k : Code) (r s : Fin 3) (hne : r ≠ s) :
    atFace (w i) (readAt w i) k r s =
    atFace (w (step i k)) (readAt w (step i k)) (flipCode k) r s := by
  have H := (edgeMap (pairing w)).across (i,tet (w i) k) (miss (w i) k)
    (vertex (w i) k r) (vertex (w i) k s)
    (vertex_ne _ _ _) (vertex_ne _ _ _) (vertex_inj _ _ _ _ hne)
  rw [face_vertex,face_vertex,face_mate] at H
  exact H

theorem internal_read (i : ZMod n) : Internal (w i) (readAt w i) := by
  intro k hk r s hrs
  have h := read_across w i k r s hrs
  rw [step, if_pos hk] at h
  exact h

theorem join_read (i : ZMod n) (p : Fin 6) :
    R (w i) (readAt w i) p = L (w (i+1)) (readAt w (i+1)) p := by
  fin_cases p
  · exact read_across w i 10 0 1 (by decide)
  · exact read_across w i 10 0 2 (by decide)
  · exact read_across w i 10 1 2 (by decide)
  · exact read_across w i 11 0 2 (by decide)
  · exact read_across w i 11 1 2 (by decide)
  · exact read_across w i 11 0 1 (by decide)

def color (s : SlotAt (Tet n)) := short (w s.1.1) s.1.2 s.2

theorem color_across (i : ZMod n) (t : Fin 3) (u j l : Fin 4)
    (hj : j ≠ u) (hl : l ≠ u) (hjl : j ≠ l) :
    color w ((i,t),Glue.index j l) =
      color w ((pairing w).mate (i,t) u,Glue.index
        ((pairing w).label (i,t) u j) ((pairing w).label (i,t) u l)) := by
  obtain ⟨k,rt,ru⟩ : ∃ k, tet (w i) k = t ∧ miss (w i) k = u := by
    have H := face_index w ((i,t),u)
    exact ⟨_,congrArg (fun f => f.1.2) H,congrArg Prod.snd H⟩
  subst t u
  obtain ⟨r,rfl⟩ := vertex_surj _ _ j hj
  obtain ⟨s,rfl⟩ := vertex_surj _ _ l hl
  have hrs : r ≠ s := fun h => hjl (congrArg _ h)
  rw [face_mate, face_vertex,face_vertex]
  exact short_preserved (w i) (w (step i k)) k (fun h => by rw [step,if_pos h]) r s hrs

def edgeColor : Edge (pairing w) → Bool :=
  Quot.lift (color w) (by
    intro a b hab
    cases hab with
    | face t u j k hj hk hjk => exact color_across w t.1 t.2 u j k hj hk hjk)

def ofBool (b : Bool) : Edge (pairing w) :=
  L (w 0) (readAt w 0) (if b then 5 else 3)

theorem edgeColor_ofBool (b : Bool) : edgeColor w (ofBool w b) = b := by
  have H : ∀ a b : Bool, L a (short a) (if b then 5 else 3) = b := by decide
  cases b
  · exact H (w 0) false
  · exact H (w 0) true

variable [NeZero n]

theorem read_formula (i : ZMod n) (t : Fin 3) (j : Fin 6) :
    read (pairing w) ((i,t),j) = ofBool w (short (w i) t j) :=
  path_quotient w (readAt w) (internal_read w) (join_read w) i t j

def twoEdges : Edge (pairing w) ≃ Bool where
  toFun := edgeColor w
  invFun := ofBool w
  right_inv := edgeColor_ofBool w
  left_inv e := by
    obtain ⟨⟨⟨i,t⟩,j⟩,rfl⟩ := onto (pairing w) e
    exact (read_formula w i t j).symm

theorem local_count : ∀ a b : Bool,
    (∑ t : Fin 3, ∑ j : Fin 6, if short a t j = b then 1 else 0 : ℕ) =
    (if b then 5 else 13) := by decide

theorem degree_eq (b : Bool) :
    degree (pairing w) (ofBool w b) = (if b then 5 else 13) * n := by
  classical
  have filters : slots (pairing w) (ofBool w b) =
      Finset.univ.filter (fun s => color w s = b) := by
    apply Finset.filter_congr
    intro s _
    rw [← (twoEdges w).injective.eq_iff]
    change edgeColor w (read (pairing w) s) = edgeColor w (ofBool w b) ↔ _
    rw [edgeColor_ofBool]
    rfl
  unfold degree
  rw [filters,Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ i : ZMod n, ∑ t : Fin 3, ∑ j : Fin 6, if short (w i) t j = b then 1 else 0 : ℕ) = _
  simp only [local_count, Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul]
  exact Nat.mul_comm _ _

theorem seven (hn : 2 ≤ n) : Seven (pairing w) := by
  intro e
  obtain ⟨b,rfl⟩ := (twoEdges w).symm.surjective e
  change 7 ≤ degree (pairing w) (ofBool w b)
  rw [degree_eq]
  cases b <;> simp <;> omega

end CFMPA.Family
