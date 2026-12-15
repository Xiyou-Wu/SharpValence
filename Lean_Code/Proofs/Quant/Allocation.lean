import Lean_Code.Proofs.Quant.Charges

/-! R2 ch:real. Collect charges for each ordered pair. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical
variable {n : ℕ} (x y : (p n).Ticket)

theorem direct_charge :
    direct n x y + ∑ u, directEdge n x y u =
      if (p n).same x.parent y.parent then
        (style n x.parent).onRow x.role y.role x.slot y.slot else 0 := by
  by_cases he : (p n).same x.parent y.parent
  · have hs := (labeled n).equal he
    by_cases hr : x.role = y.role
    · simp only [hr,direct,directEdge,onRow,he,true_and,↓reduceIte,Fintype.sum_bool,StepTo,
      Bool.false_eq_true,spawned,hs]
      split_ifs <;> first | omega | ring
    simp [direct,directEdge,hr,onRow]
  simp [direct,directEdge,he]

theorem indirect_charge (u : Bool) :
    indirect n x y u + indirectEdge n x y u =
      if (p n).near x.parent y.parent u then
        (style n x.parent).across (style n y.parent) u x.role y.role x.slot y.slot else 0 := by
  have hn : (p n).near y.parent x.parent (!u) ↔ (p n).near x.parent y.parent u :=
    ⟨fun h => by simpa using (stable n).swap h,fun h => (stable n).swap h⟩
  simp only [indirect,indirectEdge,Program.crossing,hn,Bool.not_not,across,← (aligned n _).1]
  by_cases he : (p n).near x.parent y.parent u
  · cases hr : x.role <;> cases hs : y.role <;> simp [he,and_comm]
  simp [he]

theorem due_le_charge :
    due n x y ≤ charge n x.parent y.parent x.role y.role x.slot y.slot := by
  have h := sum_le_sum (s := univ) (fun u _ => due_edge x y u)
  rw [sum_add_distrib] at h
  have e := sum_congr (s₁ := univ) rfl (fun u _ => indirect_charge x y u)
  rw [sum_add_distrib] at e
  unfold due coeff charge
  linarith only [due_diag x y,h,e,direct_charge x y]

end CFMPA.Quant.Physical
