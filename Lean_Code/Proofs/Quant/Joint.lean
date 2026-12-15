import Lean_Code.Proofs.Quant.Representatives

/-! R2 ch:real. Exact accounting at a common virtual apex, independently
of physical coincidence. Every allowed zero contribution is retained. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V) {n : ℕ}

theorem received {k} {f : a.flow.Mass} (h : a.flow.Good f k) (hn : k ≤ n)
    (x : (p n).Ticket) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    (∑ y : (p n).Ticket, if matchRow x y then f (n+1) y else 0) =
      spokeMass n (f n) x.parent * share n x := by
  rw [share,← a.distribute h hn x.parent x.role x.slot (usable x).1]
  letI : Fintype (p n).Ticket := finiteX (n+1)
  exact sum_congr rfl fun y _ => if_congr (by simp [matchRow,eq_comm]) rfl rfl

theorem merger {k} {f : a.flow.Mass} (h : a.flow.Good f k) (hn : k ≤ n)
    (x y : (p n).Ticket) (he : (p n).equivalent x y) (hne : x.slot ≠ y.slot) :
    spokeMass (n+1) (f (n+1)) x =
      spokeMass n (f n) x.parent * share n x + spokeMass n (f n) y.parent * share n y := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  rw [←a.received h hn x,←a.received h hn y,←sum_add_distrib]
  change (∑ z : (p n).Ticket, if (p n).equivalent x z then f (n+1) z else 0) = _
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : matchRow x z
  · have hy : ¬matchRow y z := fun hy => hne (hx.2.2.trans hy.2.2.symm)
    rw [if_pos hx,if_neg hy,if_pos (show (p n).equivalent x z from .inl hx),add_zero]
  rw [if_neg hx,zero_add]
  exact if_congr ⟨fun hz => two_rows x y z he hz (fun hm => hne hm.2.2) hx,
    fun hz => (stable n).along he (.inl hz)⟩ rfl rfl

theorem initial_single (x : root.Ticket)
    (h : x.role = true ∨ (0 < x.slot ∧ x.slot < root.last x.parent)) (f : X 1 → ℝ) :
    spokeMass 1 f x = f x := by
  letI : Fintype root.Ticket := finiteX 1
  change (∑ y : root.Ticket, if root.equivalent x y then f y else 0) = f x
  rw [sum_eq_single x,if_pos (root.equivalent_refl _)]
  · rintro ⟨i,r,j,hj,hq⟩ _ hn
    rw [if_neg]
    rintro (⟨he,hb,hl⟩|⟨hr,_,u,v,hu,_⟩)
    · obtain ⟨a,b,c,hc,h⟩ := x
      change a = i at he
      change b = r at hb
      change c = j at hl
      subst i r j
      exact hn rfl
    rcases h with hh|⟨ha,hb⟩
    · simp [hh] at hr
    cases u <;> simp [tip] at hu <;> omega
  simp

theorem initial_pair (x y : root.Ticket) (h : root.equivalent x y) (hne : x.slot ≠ y.slot)
    (f : X 1 → ℝ) : spokeMass 1 f x = f x + f y := by
  letI : Fintype root.Ticket := finiteX 1
  have aux (u v : root.Ticket) : matchRow (n := 0) u v ↔ u = v := by
    constructor
    · obtain ⟨i,b,j,hj,ho⟩ := u
      obtain ⟨l,c,m,hm,hp⟩ := v
      rintro ⟨(he : i = l),(hb : b = c),(hl : j = m)⟩
      subst l c m
      rfl
    rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  have eq (z : root.Ticket) : (if root.equivalent x z then f z else 0) =
      (if x = z then f z else 0) + (if y = z then f z else 0) := by
    by_cases e : x = z
    · subst z
      rw [if_pos (root.equivalent_refl _),if_pos rfl,
        if_neg (show y ≠ x from fun g => hne (g.symm ▸ rfl)),add_zero]
    rw [if_neg e,zero_add]
    apply if_congr _ rfl rfl
    exact ⟨fun hz => (aux _ _).mp (two_rows (n := 0) x y z h hz
      (fun hh => hne hh.2.2) (fun hh => e ((aux _ _).mp hh))),fun hz => hz ▸ h⟩
  change (∑ y : root.Ticket, if root.equivalent x y then f y else 0) = _
  simp only [eq,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

end CFMPA.Quant.Physical.Tower.Address
