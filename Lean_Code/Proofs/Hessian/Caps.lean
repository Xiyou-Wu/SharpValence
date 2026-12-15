import Lean_Code.Proofs.Cover.Positions

/-! Initial mass of a whole virtual position. A nontrivial class contains
two tip contributions from neighbouring radial spokes. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

private theorem ticket_ext {x y : root.Ticket} (hp : x.parent = y.parent)
    (hr : x.role = y.role) (hs : x.slot = y.slot) : x = y := by
  cases x; cases y
  simp only at hp hr hs
  subst_vars
  rfl

private def Follow (x y : root.Ticket) :=
  x.slot = 3 ∧ y.slot = 0 ∧ ∃ (s : Bool) (i j : Fin 7), x.parent = some (s,i) ∧
    y.parent = some (s,j) ∧ i.val+1 = j.val

private theorem tips {x y : root.Ticket} (he : root.equivalent x y) (hne : x ≠ y) :
    x.role = false ∧ y.role = false ∧ (Follow x y ∨ Follow y x) := by
  rcases he with ⟨hp,hr,hs⟩|⟨hx,hy,u,v,ha,hb,hc,_,_,hn⟩
  · exact (hne (ticket_ext hp hr hs)).elim
  subst v
  refine ⟨hx,hy,?_⟩
  rcases hi : x.parent with _|⟨a,i⟩ <;> rcases hj : y.parent with _|⟨b,j⟩ <;>
    simp [root,hi,hj] at hn
  obtain ⟨rfl,hh⟩ := hn
  cases u <;> simp [root,tip,hi,hj,StepTo] at ha hb hh
  · exact .inr ⟨hb,ha,a,j,i,hj,hi,hh⟩
  exact .inl ⟨ha,hb,a,i,j,hi,hj,hh⟩

private theorem partner {x y z : root.Ticket} (hy : root.equivalent x y) (hne : x ≠ y)
    (hz : root.equivalent x z) (hne' : x ≠ z) : y = z := by
  obtain ⟨_,hy',h₁⟩ := tips hy hne
  obtain ⟨_,hz',h₂⟩ := tips hz hne'
  apply ticket_ext _ (hy'.trans hz'.symm)
  all_goals unfold Follow at h₁ h₂; grind

private def shareN (x : root.Ticket) := (style 0 x.parent).value[x.slot]?.getD 0

private theorem scaled (k : Option ℕ) (x : root.Ticket) :
    weight k 1 x = if root.flow x.parent = k then (shareN x:ℝ)/10000 else 0 := by
  have he (r : Root) : initial r = ((style 0 r).value.sum:ℝ)/10000 := by
    rcases r with _|⟨s,i⟩
    · change 1 = (angle.value.sum:ℝ)/10000
      norm_num [value]
    change initial (some (s,i)) = ((radial i).value.sum:ℝ)/10000
    fin_cases i <;> norm_num [initial,value] <;> decide
  have hp : 0 < ((style 0 x.parent).value.sum:ℝ) := by exact_mod_cast (total _).1
  change (if root.flow x.parent = k then initial x.parent else 0) *
    (style 0 x.parent).rate x.slot = _
  rw [he,rate,shareN]
  split
  · field_simp
  exact zero_mul _

private theorem lone (k : Option ℕ) (x : root.Ticket) :
    weight k 1 x ≤ if k = none then 0.212 else 0.06 := by
  rw [scaled]
  split
  · next h =>
      subst k
      rcases hi : x.parent with _|⟨a,i⟩
      · have hb : ∀ j : Fin 5, angle.value[j.val]?.getD 0 ≤ 2120 := by decide
        have hn := x.le
        rw [hi] at hn
        have hh : shareN x ≤ 2120 := by
          unfold shareN
          rw [hi]
          exact hb ⟨x.slot,Nat.lt_succ_of_le hn⟩
        have hc : (shareN x:ℝ) ≤ 2120 := by exact_mod_cast hh
        rw [if_pos (show root.flow none = none from rfl)]
        linarith
      have hb : ∀ i : Fin 7, ∀ j : Fin 4, (radial i).value[j.val]?.getD 0 ≤ 600 := by decide
      have hn := x.le
      rw [hi] at hn
      have hh : shareN x ≤ 600 := by
        unfold shareN
        rw [hi]
        exact hb i ⟨x.slot,Nat.lt_succ_of_le hn⟩
      have hc : (shareN x:ℝ) ≤ 600 := by exact_mod_cast hh
      split <;> linarith
  split <;> norm_num

private theorem paired {x y : root.Ticket} (k : Option ℕ) (h : Follow x y) :
    weight k 1 x + weight k 1 y ≤ if k = none then 0.212 else 0.06 := by
  obtain ⟨hx,hy,b,i,j,hi,hj,e⟩ := h
  have hb : ∀ i j : Fin 7, i.val+1 = j.val →
      (radial i).value[3]?.getD 0 + (radial j).value[0]?.getD 0 ≤ 600 := by decide
  have hh : shareN x + shareN y ≤ 600 := by
    unfold shareN
    rw [hi,hj,hx,hy]
    exact hb i j e
  have hc : (shareN x:ℝ) + shareN y ≤ 600 := by exact_mod_cast hh
  rw [scaled,scaled]
  split_ifs <;> linarith only [hc,Nat.cast_nonneg (α:=ℝ) (shareN x),Nat.cast_nonneg (α:=ℝ) (shareN y)]

theorem initial_cap (k : Option ℕ) (x : root.Ticket) :
    letI : Fintype root.Ticket := finiteX 1
    (∑ y : root.Ticket, if root.equivalent x y then weight k 1 y else 0) ≤
      if k = none then 0.212 else 0.06 := by
  letI : Fintype root.Ticket := finiteX 1
  rw [← sum_filter]
  by_cases he : ∃ y, root.equivalent x y ∧ x ≠ y
  · obtain ⟨y,hy,hne⟩ := he
    have hh : univ.filter (root.equivalent x) = {x,y} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hz
        by_cases h : x = z
        · exact .inl h.symm
        exact .inr (partner hy hne hz h).symm
      rintro (rfl|rfl)
      · exact root.equivalent_refl _
      exact hy
    rw [hh,sum_pair hne]
    rcases (tips hy hne).2.2 with h|h
    · exact paired k h
    rw [add_comm]
    exact paired k h
  have hh : univ.filter (root.equivalent x) = {x} := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hz => (not_not.mp (fun h => he ⟨z,hz,h⟩)).symm,
      by rintro rfl; exact root.equivalent_refl _⟩
  rw [hh,sum_singleton]
  exact lone k x

theorem group_initial_cap (k : Option ℕ) (c : Position 0) :
    group 0 (weight k 1) c ≤ if k = none then 0.212 else 0.06 := by
  obtain ⟨x,rfl⟩ := position_surjective 0 c
  apply le_trans _ (initial_cap k x)
  unfold group
  refine sum_le_sum fun y _ => ?_
  by_cases he : y.role = false ∧ position 0 y = position 0 x
  · have hh : root.equivalent x y := (position_eq 0 x y).mp he.2.symm
    rw [if_pos he,if_pos hh]
  rw [if_neg he]
  split
  · exact weight_nonneg _ _ _
  exact le_rfl

theorem angular_cap (c : Position 0) : group 0 (weight none 1) c ≤ 0.212 := by
  simpa using group_initial_cap none c

theorem radial_cap (s : Bool) (c : Position 0) : group 0 (weight (some s.toNat) 1) c ≤ 0.06 := by
  simpa using group_initial_cap (some s.toNat) c

end CFMPA.Quant.Physical
