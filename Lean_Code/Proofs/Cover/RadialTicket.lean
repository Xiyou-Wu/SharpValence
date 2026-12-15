import Lean_Code.Proofs.Cover.FlowBudget
import Lean_Code.Proofs.RadialTable
import Lean_Code.Proofs.Quant.Dye

/-! R2 ch:first. The 20 initial positions comprise 14 private vertices
and 6 tips. The vanishing shares at the two possible gaps do not
determine a physical location. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical

def slot (u : U) (j : Fin 7) : ℕ :=
  match u with
  | .inl (_,b) => 1+b.toNat
  | .inr i => if j.val = i.val then 3 else 0

def tag (j : Fin 7) (m : ℕ) : U :=
  if m = 0 then .inr ⟨j.val-1,by omega⟩
  else if m = 3 then .inr ⟨min j.val 5,by omega⟩
  else .inl (j,decide (m = 2))

set_option maxHeartbeats 800000 in
theorem table : ∀ u j, 0 < units u j →
    tag j (slot u j) = u ∧ units u j = entry j (slot u j) ∧ slot u j ≤ 3 ∧
    ¬(slot u j = 0 ∧ j = 0) ∧ ¬(slot u j = 3 ∧ j = 6) := by decide +kernel

theorem inverse : ∀ j (m : Fin 4), 0 < entry j m.val →
    slot (tag j m.val) j = m.val ∧ units (tag j m.val) j = entry j m.val := by decide +kernel

theorem positive (u j) : 0 < coeff u j ↔ 0 < units u j := by
  simp [coeff]

def ticket (s b : Bool) (u : U) (j : Fin 7) : root.Ticket :=
  if h : 0 < units u j then
    ⟨some (s,j),b,slot u j,(table _ _ h).2.2.1,by
      rintro v hv ⟨w,ho,_⟩
      rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (table _ _ h).2.2.2.1 ⟨hv,rfl⟩
      exact (table _ _ h).2.2.2.2 ⟨hv,rfl⟩⟩
  else ⟨some (s,j),b,1,by change 1 ≤ 3;decide,by
    intro v hv;cases v <;> simp [root,tip] at hv⟩

theorem parent (s b u j) : (ticket s b u j).parent = some (s,j) := by
  unfold ticket;split <;> rfl
theorem role (s b u j) : (ticket s b u j).role = b := by
  unfold ticket;split <;> rfl
theorem where_at (s b) {u j} (h : 0 < coeff u j) : (ticket s b u j).slot = slot u j := by
  rw [ticket,dif_pos ((positive _ _).mp h)]

abbrev side (s : Bool) := weight (some s.toNat)

theorem initial_sum (s : Bool) (j : Fin 7) : initial (some (s,j)) =
    ((Style.radial j).value.sum : ℝ) / 10000 := by
  fin_cases j <;> norm_num [initial,Style.value] <;> decide

theorem mass_at {s j} {x : root.Ticket} (he : x.parent = some (s,j)) :
    side s 1 x = (entry j x.slot : ℝ) / 10000 := by
  change (if root.flow x.parent = some s.toNat then initial x.parent else 0) *
    (style 0 x.parent).rate x.slot = _
  rw [he,if_pos (show root.flow (some (s,j)) = some s.toNat from rfl),initial_sum]
  change ((Style.radial j).value.sum : ℝ) / 10000 * ((entry j x.slot : ℝ) /
    ((Style.radial j).value.sum : ℝ)) = _
  have hp : (0:ℝ) < ((Style.radial j).value.sum : ℝ) := by
    exact_mod_cast (Style.total _).1
  field_simp

theorem charge (s b) {u j} (h : 0 < coeff u j) :
    side s 1 (ticket s b u j) = coeff u j := by
  rw [mass_at (parent s b u j),where_at s b h,coeff,(table _ _ ((positive _ _).mp h)).2.1]

theorem recover (s) (x : root.Ticket) (h : side s 1 x ≠ 0) :
    ∃ j, x.parent = some (s,j) ∧ 0 < coeff (tag j x.slot) j ∧
      ticket s x.role (tag j x.slot) j = x := by
  have H := weight_only _ _ _ h
  change root.flow x.parent = some s.toNat at H
  obtain ⟨j,hj⟩ : ∃ j, x.parent = some (s,j) := by
    cases e : x.parent with
    | none => rw [e] at H; contradiction
    | some z =>
      obtain ⟨b,j⟩ := z
      rw [e] at H
      cases b <;> cases s <;> first | exact ⟨_,rfl⟩ | simp [root] at H
  have hl := x.le
  rw [hj] at hl
  change x.slot ≤ 3 at hl
  have hp : 0 < entry j x.slot := by
    rw [mass_at hj] at h
    exact Nat.pos_of_ne_zero (fun e => h (by simp [e]))
  obtain ⟨he,hc⟩ := inverse j ⟨x.slot,Nat.lt_succ_of_le hl⟩ hp
  have hu := (positive (tag j x.slot) j).mpr (hc.symm ▸ hp)
  refine ⟨j,hj,hu,?_⟩
  have hp' := parent s x.role (tag j x.slot) j
  have hr := role s x.role (tag j x.slot) j
  have hs := (where_at s x.role hu).trans he
  generalize ticket s x.role (tag j x.slot) j = y at *
  cases y;cases x;simp_all

theorem id_u {s b u j u' j'} (h : 0 < coeff u j) (h' : 0 < coeff u' j')
    (he : ticket s b u j = ticket s b u' j') : u = u' ∧ j = j' := by
  have e := congrArg Program.Ticket.parent he
  simp [parent] at e
  subst j'
  have ee := congrArg Program.Ticket.slot he
  rw [where_at s b h,where_at s b h'] at ee
  exact ⟨(table _ _ ((positive _ _).mp h)).1.symm.trans ((congrArg (tag j) ee).trans
    (table _ _ ((positive _ _).mp h')).1),rfl⟩

end CFMPA.Radial
