import Lean_Code.Proofs.Cover.ActualFlow

/-! R2 ch:real, last paragraph. Throughput is the sum of precisely
the center-child contributions, irrespective of direction. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

namespace Address
variable (a : Address w V)

theorem at_center {l : ℕ} {u : a.flow.Mass} (h : a.flow.Good u l)
    (n) (hn : l ≤ n) (v : V) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    a.flow.atLayer u n v = ∑ y : (p n).Ticket,
      if y.role = false ∧ a.code (n+1) (w.r (n+1) y).d = v then u (n+1) y else 0 := by
  let f (y : (p n).Ticket) := if y.role = false ∧ a.code (n+1) (w.r (n+1) y).d = v
    then u (n+1) y else 0
  letI : ∀ i, Fintype (a.flow.X i) := a.flow.finite
  change _ = ∑ y : a.flow.X (n+1), f y
  rw [a.flow.split_sum n,Flow.atLayer]
  refine sum_congr rfl fun y hy => ?_
  change (p n).Ticket at y
  have eq := (a.segment n y (mem_filter.mp hy).2).2.2.2
  have he : u (n+1) y.flip = u (n+1) y := h.twin hn y
  have hd : (w.r (n+1) y.flip).d = (w.r (n+1) y).d := by rw [d,d];rfl
  change (if a.dst (n+1) y = v then u (n+1) y else 0) = f y + f y.flip
  unfold f
  rw [he,eq,hd]
  cases e : y.role <;> simp [Program.Ticket.flip,e]

theorem center (k : Option ℕ) (n) (v : V) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    a.flow.atLayer (weight k) n v = ∑ y : (p n).Ticket,
      if y.role = false ∧ a.code (n+1) (w.r (n+1) y).d = v then weight k (n+1) y else 0 :=
  a.at_center (a.good k) n (Nat.zero_le _) v

theorem served {k : Option ℕ} {v : V} (h : a.flow.b (weight k) v ≠ 0) :
    ∃ n, v ∈ a.G n ∧ ∃ y : (p n).Ticket, y.role = false ∧
      a.code (n+1) (w.r (n+1) y).d = v ∧ (p (n+1)).flow y = k := by
  by_cases hv : ∃ n, v ∈ a.G n
  · obtain ⟨n,hv⟩ := hv
    refine ⟨n,hv,?_⟩
    rw [a.flow.layer_eq _ hv,a.center] at h
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
    split at hy
    next h => exact ⟨y,h.1,h.2,weight_only _ (n+1) _ hy⟩
    exact (hy rfl).elim
  exact (h (dif_neg hv)).elim

theorem unique {i j : Option ℕ} {v : V}
    (hi : a.flow.b (weight i) v ≠ 0) (hj : a.flow.b (weight j) v ≠ 0) : i = j := by
  obtain ⟨n,hv,x,_,hx,he⟩ := a.served hi
  obtain ⟨m,hw,y,_,hy,hf⟩ := a.served hj
  have e : m = n := by
    by_contra h
    exact disjoint_left.mp (a.apart _ _ h) hw hv
  subst m
  exact he.symm.trans ((w.disjoint n x y ((a.code _).injective (hx.trans hy.symm))).trans hf)

theorem disjoint {i j : Option ℕ} (h : i ≠ j) :
    Disjoint (Function.support (a.flow.b (weight i))) (Function.support (a.flow.b (weight j))) :=
  Set.disjoint_left.mpr fun _ hv hw => h (a.unique hv hw)

theorem old_zero {l : ℕ} (u : a.flow.Mass) {v : V}
    (hv : v ∈ a.level l) : a.flow.after l u v = 0 := by
  unfold Flow.after
  split
  · rfl
  next hn =>
    unfold Flow.b
    split
    next hh =>
      have hi : hh.choose < l := by
        by_contra! e
        exact (mem_sdiff.mp hh.choose_spec).2 (a.mono e hv)
      exact (hn (mem_biUnion.mpr ⟨_,mem_range.mpr hi,hh.choose_spec⟩)).elim
    rfl

end Address
end CFMPA.Quant.Physical.Tower
