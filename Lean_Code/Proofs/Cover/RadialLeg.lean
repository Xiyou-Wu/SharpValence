import Lean_Code.Proofs.Cover.RadialLocation

/-! R2 §6. The incoming leg is conditioned on a position and the
outgoing leg on both that position and the old endpoint. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


def inlet (s : Bool) (u : U) : Finset (X 1) :=
  (univ.filter fun j => 0 < coeff u j).image (fun j => (ticket s false u j : X 1))

def outlet (s : Bool) (u : U) (j : Fin 7) : Finset (X 1) :=
  if 0 < coeff u j then {ticket s true u j} else ∅

theorem mem_inlet {s u} {x : root.Ticket} :
    x ∈ inlet s u ↔ ∃ j, 0 < coeff u j ∧ ticket s false u j = x := by simp [inlet]

theorem mem_outlet {s u j} {x : root.Ticket} :
    x ∈ outlet s u j ↔ 0 < coeff u j ∧ ticket s true u j = x := by
  unfold outlet
  split <;> simp_all [eq_comm]

def mass (s : Bool) (S : Finset (X 1)) := ∑ x ∈ S, side s 1 x

theorem in_mass (s u) : mass s (inlet s u) = ∑ j, coeff u j := by
  have inj : Function.Injective (fun j => (ticket s false u j : X 1)) := by
    intro i j h
    simpa [parent] using congrArg Program.Ticket.parent h
  let L := univ.filter (fun j => 0 < coeff u j)
  calc
    _ = ∑ j ∈ L, side s 1 (ticket s false u j) := sum_image (f := side s 1) (s := L) inj.injOn
    _ = ∑ j ∈ L, coeff u j := sum_congr rfl fun j hj => charge s false (mem_filter.mp hj).2
    _ = _ := sum_subset (filter_subset _ _) fun j hj hn =>
      le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj,h⟩)) (coeff_nonneg _ _)

theorem out_mass (s u j) : mass s (outlet s u j) = coeff u j := by
  unfold mass outlet
  split
  next h => rw [sum_singleton,charge s true h]
  next h => exact (sum_empty).trans (le_antisymm (coeff_nonneg _ _) (le_of_not_gt h))

def seed (s : Bool) (S : Finset (X 1)) (x : X 1) :=
  if x ∈ S then side s 1 x / mass s S else 0

def leg (s : Bool) (S : Finset (X 1)) := afterOne (seed s S)

theorem seed_nonneg (s S x) : 0 ≤ seed s S x := by
  unfold seed
  split
  · exact div_nonneg (weight_nonneg _ _ _)
      (sum_nonneg fun _ _ => weight_nonneg _ _ _)
  exact le_rfl

theorem leg_good (s S) : a.flow.Good (leg s S) 1 := by
  refine ⟨afterOne_nonneg (seed_nonneg s S),?_,?_⟩
  · intro n hn
    obtain rfl : n = 0 := by omega
    exact fun _ => rfl
  exact fun _ hn x => afterOne_step _ hn x

def density (s : Bool) (S : Finset (X 1)) (v : Support a) :=
  a.flow.after 1 (leg s S) v.val

def F : Annulus.Flow (Fin 7) U (Fin 4) (Support a) where
  endpt := endpt
  apex _ := apex
  loc := loc a
  plain _ := plain
  μ := 0.028
  hμ := by norm_num
  pos _ := plain_nonneg
  incoming s u := density a s (inlet s u)
  outgoing s u j := density a s (outlet s u j)
  ip s u v := (leg_good a s (inlet s u)).after_nonneg v.val
  op s u j v := (leg_good a s (outlet s u j)).after_nonneg v.val

end CFMPA.Radial
