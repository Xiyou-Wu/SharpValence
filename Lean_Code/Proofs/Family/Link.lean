import Lean_Code.Proofs.Family.Match

/-! R2 §11, the combinatorial link of the unique ideal vertex.
A corner is an end of an edge. A triangle is a tetrahedron-vertex pair.
A side occurrence is a corner on a face, paired to one other occurrence. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Spec
open scoped Classical
variable {n : ℕ} [NeZero n] (w : Word n)

abbrev LinkVertex := Σ e : Edge (pairing w), ↥(Review.poles (pairing w) e)
abbrev LinkTriangle (n : ℕ) := Tet n × Fin 4

theorem link_vertices : Nat.card (LinkVertex w) = 4 := by
  letI : Fintype (Edge (pairing w)) := Fintype.ofEquiv Bool (twoEdges w).symm
  have H := (Review.noReturn_iff_two_poles _).mp (noReturn w)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe,H,Finset.sum_const,Finset.card_univ,
    Fintype.card_congr (twoEdges w),Fintype.card_bool,smul_eq_mul]

theorem link_triangles : Nat.card (LinkTriangle n) = 12*n := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,tet_card,Fintype.card_fin]
  omega

def sideMate (s : Flags.Flag (Tet n)) : Flags.Flag (Tet n) :=
  ((flags w).mate s.1, (flags w).perm s.1 s.2)

omit [NeZero n] in
theorem sideMate_twice (s : Flags.Flag (Tet n)) : sideMate w (sideMate w s) = s := by
  unfold sideMate
  exact Prod.ext ((flags w).twice _) ((flags w).inverse _ _)

omit [NeZero n] in
theorem sideMate_ne (s : Flags.Flag (Tet n)) : sideMate w s ≠ s :=
  fun h => (flags w).different s.1 (congrArg Prod.fst h)

/-- The side in the left half of a pair is the unique representative.
Internal codes 0,2,4,6 and external codes 10,11 represent the six pairs. -/
def chosen : Code → Bool := ![true,false,true,false,true,false,true,false,false,false,true,true]

def isRep (s : Flags.Flag (Tet n)) := chosen (indexOf w s.1)

omit [NeZero n] in
theorem side_other (s : Flags.Flag (Tet n)) : isRep w (sideMate w s) = !(isRep w s) := by
  have H : ∀ k, chosen (flipCode k) = !(chosen k) := by decide
  change chosen (indexOf w (mate w s.1)) = _
  rw [mate,index_face,H]
  rfl

abbrev LinkSide := {s : Flags.Flag (Tet n) // isRep w s = true}

theorem link_sides : Nat.card (LinkSide w) = 18*n := by
  let e : Equiv.Perm (Flags.Flag (Tet n)) :=
    ⟨sideMate w,sideMate w,sideMate_twice w,sideMate_twice w⟩
  let f := fun s => if isRep w s then (1:ℕ) else 0
  have he : (∑ s, f s) + ∑ s, f s = Fintype.card (Flags.Flag (Tet n)) := by
    conv_lhs => rhs; rw [← Equiv.sum_comp e f]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _s : Flags.Flag (Tet n), (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro s _
        change f s + f (sideMate w s) = _
        unfold f
        rw [side_other]
        cases isRep w s <;> decide
      _ = _ := by simp
  rw [Fintype.card_prod,Fintype.card_prod,tet_card,Fintype.card_fin,Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  change (∑ s, f s) = _
  omega

theorem link_euler : (Nat.card (LinkVertex w) : ℤ) - Nat.card (LinkSide w) +
    Nat.card (LinkTriangle n) = 2 - 2 * (3*(n:ℤ)-1) := by
  rw [link_vertices,link_sides,link_triangles]
  omega

end CFMPA.Family
