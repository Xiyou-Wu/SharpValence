import Lean_Code.Proofs.Quant.Budgets
import Lean_Code.Proofs.Quant.Colored

/-! R2 ch:first, mixed budget of the eight actual colors. Contributions
to the center start at generation two. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

theorem leaf_total (s : Bool) (i : Fin 7) (g : ℕ → ℝ)
    (hz : ∀ j, j ≤ 3 → ¬(radial i).usable j → g j = 0) :
    letI : Fintype root.Ticket := finiteX 1
    ∑ y : root.Ticket, (if y.parent = some (s,i) ∧ y.role = true then g y.slot else 0) =
      ∑ j ∈ range 4, g j := by
  let f (z : Root) (b : Bool) (j : ℕ) := if z = some (s,i) ∧ b = true then g j else 0
  have he (z b j) (h : j ≤ (style 0 z).last) (hu : ¬(style 0 z).usable j) : f z b j = 0 := by
    unfold f
    split
    next h' => obtain ⟨rfl,_⟩ := h'; exact hz _ h hu
    rfl
  letI : Fintype (p 0).Ticket := finiteX 1
  change (∑ y : (p 0).Ticket, f y.parent y.role y.slot) = _
  rw [ticket_sum 0 f he]
  change (∑ z : Root, ∑ b : Bool, ∑ j ∈ range ((style 0 z).last+1), f z b j) = _
  rw [sum_eq_single (some (s,i))]
  · simp [f,p,schedule,style,Style.last]
  · intro j _ hj
    simp [f,hj]
  simp

theorem unpainted {i : Fin 7} {j} (hj : j ≤ 3) (hu : ¬(radial i).usable j) :
    colored i j = 0 := by
  unfold Style.usable at hu
  push Not at hu
  obtain ⟨u,he,b,hm⟩ := hu hj
  rcases hm.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [colored]

theorem leaf_charge (x y : root.Ticket) (h : y.role = true) :
    charge 0 x.parent y.parent x.role y.role x.slot y.slot =
    if x.parent = y.parent ∧ x.role = true then
      (style 0 y.parent).onRow true true x.slot y.slot else 0 := by
  simp only [charge,h,across,Bool.true_eq_false,and_false,↓reduceIte,ite_self,
    sum_const_zero,add_zero]
  simp only [show (p 0).same x.parent y.parent ↔ x.parent = y.parent by rfl]
  by_cases e : x.parent = y.parent
  · cases hr : x.role <;> simp [onRow,e]
  simp [e]

def costOne (i : Fin 7) (j : ℕ) :=
  ∑ l ∈ range 4, initial (some (false,i)) * (radial i).rate l *
    colored i j * (radial i).onRow true true l j

theorem inner_leaf (s : Bool) (y : root.Ticket) (i : Fin 7)
    (hy : y.parent = some (s,i)) (hr : y.role = true) :
    letI : Fintype root.Ticket := finiteX 1
    ∑ x : root.Ticket, weight (some s.toNat) 1 x * tint s 1 y *
      charge 0 x.parent y.parent x.role y.role x.slot y.slot = costOne i y.slot := by
  letI : Fintype root.Ticket := finiteX 1
  let g (l) := initial (some (false,i)) * (radial i).rate l * colored i y.slot *
      (radial i).onRow true true l y.slot
  have hz (l) (hl : l ≤ 3) (hu : ¬(radial i).usable l) : g l = 0 := by
    have hl' : l ≤ (radial i).last := hl
    simp [g,unused hl' hu]
  rw [← show ∑ l ∈ range 4, g l = costOne i y.slot from rfl,← leaf_total s i g hz]
  apply sum_congr rfl
  intro x _
  rw [leaf_charge x y hr,hy]
  by_cases h : x.parent = some (s,i) ∧ x.role = true
  · rw [if_pos h,if_pos h]
    have hw : weight (some s.toNat) 1 x = initial (some (false,i)) * (radial i).rate x.slot := by
      change (if root.flow x.parent = some s.toNat then initial x.parent else 0) *
        (style 0 x.parent).rate x.slot = _
      rw [h.1,if_pos (by rfl)]
      rfl
    have ht : tint s 1 y = colored i y.slot := by
      change tintStart s y = _
      simp [tintStart,hy,hr]
    rw [hw,ht]
    rfl
  rw [if_neg h,if_neg h,mul_zero]

theorem mixed_sum (s : Bool) :
    letI : Fintype root.Ticket := finiteX 1
    ∑ x : root.Ticket, ∑ y : root.Ticket, weight (some s.toNat) 1 x * tint s 1 y *
      charge 0 x.parent y.parent x.role y.role x.slot y.slot = ∑ i, mixedCost i := by
  letI : Fintype root.Ticket := finiteX 1
  have hm (i : Fin 7) : mixedCost i = ∑ y : root.Ticket,
      if y.parent = some (s,i) ∧ y.role = true then costOne i y.slot else 0 := by
    rw [leaf_total s i _ (by intro j hj hu; simp [costOne,unpainted hj hu]),mixedCost]
    exact sum_comm
  simp_rw [hm]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin 7)))]
  apply sum_congr rfl
  intro y _
  by_cases h : ∃ i, y.parent = some (s,i) ∧ y.role = true
  · obtain ⟨i,hi,hr⟩ := h
    rw [inner_leaf s y i hi hr]
    simp [hi,hr]
  have ht : tint s 1 y = 0 := by
    change tintStart s y = _
    unfold tintStart
    split
    · rfl
    next b i he =>
      exact if_neg (by rintro ⟨rfl,hb⟩; exact h ⟨i,he,hb⟩)
  push Not at h
  simp only [ht,mul_zero,zero_mul,sum_const_zero]
  symm
  exact sum_eq_zero fun i _ => if_neg (fun e => h i e.1 e.2)

end CFMPA.Quant.Physical
