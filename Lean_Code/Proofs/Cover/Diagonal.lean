import Lean_Code.Proofs.Cover.Stellar

/-! Place the first private vertex on the old edge. Insert each remaining
vertex on the current last segment towards the opposite face tip. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

theorem insert_tail (R : Surface V) (a b x y : V) (L : List V)
    (nd : [a,b,x,y].Nodup) (free : avoids R x y) (simple : L.Nodup)
    (new : ∀ v ∈ L, fresh R v) (away : ∀ v ∈ L, v ∉ [a,b,x,y]) :
    Refines (R ∪ pair x y a b) (R ∪ chain a b (x :: (L ++ [y]))) := by
  induction L generalizing R x with
  | nil => rw [List.nil_append,chain_pair];exact .refl _
  | cons z L ih =>
    have hz := new z (by simp)
    have hne := away z (by simp)
    have hnd := List.nodup_cons.mp simple
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,not_false_eq_true,
      List.nodup_nil,and_true,or_false,not_or] at nd hne
    rw [List.cons_append,chain_step,← union_assoc]
    apply Refines.trans (T := (R ∪ pair x z a b) ∪ pair z y a b)
    · rw [union_assoc]
      refine .edge R x y a b z ?_ free hz ?_ <;> simp <;> grind
    refine ih (R ∪ pair x z a b) z (by simp;grind) ?_ hnd.2 ?_ ?_
    · rintro t (ht|ht) hzt hyt
      · exact hz _ ht hzt
      have := pair_mem ht hyt
      grind
    · intro v hv
      have H := away v (by simp [hv])
      simp at H
      rintro t (ht|ht) hm
      · exact new v (by simp [hv]) _ ht hm
      have := pair_mem ht hm
      grind
    intro v hv
    have H := away v (by simp [hv])
    simp at H ⊢
    grind

theorem diagonal (R : Surface V) (a b x y : V) (L : List V)
    (nd : [a,b,x,y].Nodup) (free : avoids R a b) (simple : L.Nodup)
    (new : ∀ v ∈ L, fresh R v) (away : ∀ v ∈ L, v ∉ [a,b,x,y]) (hne : L ≠ []) :
    Refines (R ∪ pair a b x y) (R ∪ chain a b (x :: (L ++ [y]))) := by
  obtain ⟨z,L,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hz := new z (by simp)
  have hn := away z (by simp)
  have hnd := List.nodup_cons.mp simple
  rw [List.cons_append,chain_step,← union_assoc]
  apply Refines.trans (split_diagonal R a b x y z nd free hz hn)
  rw [← union_assoc]
  simp at nd hn
  refine insert_tail _ a b z y L (by simp;grind) ?_ hnd.2 ?_ ?_
  · rintro t (ht|ht) hzt hyt
    · exact hz _ ht hzt
    have := pair_mem ht hyt
    grind
  · intro v hv
    have H := away v (by simp [hv])
    simp at H
    rintro t (ht|ht) hm
    · exact new v (by simp [hv]) _ ht hm
    have := pair_mem ht hm
    grind
  intro v hv
  have H := away v (by simp [hv])
  simp at H ⊢
  grind

end CFMPA.Cover.Stellar
