import Lean_Code.Proofs.B175.Near
import Lean_Code.Proofs.B175.FlatWitness
import Lean_Code.Proofs.B175.OneBox
import Lean_Code.Proofs.B175.Edges
import Lean_Code.Proofs.B175.Cert.Residual
import Lean_Code.Proofs.Hessian.Coercive

/-! The 174 ordinary blocks control every edge, despite the flat block F. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Global Set Real
open scoped Classical
local instance finiteEdges : Fintype (Spec.Edge P) := Fintype.ofFinite _

theorem center_margin (i : Fin 147) : 1 / 10^8 < C0 i := by
  by_contra! h
  have hb : |0 - C0 i| ≤ 1 / 10^8 := by simpa [abs_of_pos (C0_pos i)] using h
  have hh := (CFMPA.B175.FlatBox.cosh_center i hb).1
  simp at hh

def centre := C0 ∘ weightId

theorem ordinary_near (t : Tet) (ht : t ≠ 174) (x : Six)
    (hx : ‖x - pull P centre t‖ ≤ 1/10^8) :
    x ∈ Hessian.domain ∧ (∀ i, cosh (x i) ≤ 28) ∧ 1 ≤ Local.disc (cosh ∘ x) := by
  have hnear (j : Fin 6) : |x j - C0 (proj (drop t) j)| ≤ 1/10^8 := by
    have hh := (norm_le_pi_norm _ j).trans hx
    simpa only [Pi.sub_apply, pull, centre, Function.comp_apply, weight_read, Real.norm_eq_abs] using hh
  have hpos (j : Fin 6) : 0 < x j := by
    linarith only [(abs_le.mp (hnear j)).1, center_margin (proj (drop t) j)]
  have box (j : Fin 6) := FlatBox.cosh_center _ (hnear j)
  have hd : 1 ≤ Local.disc (cosh ∘ x) := box_delta (drop t) ht (cosh ∘ x)
    (fun j => (box j).1.le) (fun j => (box j).2.2)
  exact ⟨⟨hpos, fun j => (Local.angle_iff_disc hpos j).mpr (zero_lt_one.trans_le hd)⟩,
    fun j => (box j).2.1,hd⟩

theorem root_near : ∃ L, Equations P L ∧ ‖L-centre‖ < 1/10^8 := by
  refine near_solution P centre _ (1/10^6) (by norm_num) (by norm_num)
    (fun e => center_margin _) ((Cert.residual P weightId weight_read sum_rule low).trans_eq
      (by norm_num)) ?_
  intro e
  obtain ⟨t,i,ht,hi⟩ := regular_drop e
  refine ⟨t,i,hi,?_⟩
  intro x v hx
  obtain ⟨hd,hb,hl⟩ := ordinary_near t ht x hx
  exact Hessian.coercive x hd hb hl v i

/-- R2, lines 76 and 179. A positive solution with a nonordinary slot. -/
theorem flat_solution :
    ∃ L, Equations P L ∧ ∃ s, dihedral P (cosh ∘ L) s ∉ Ioo 0 π := by
  obtain ⟨L,hL,h⟩ := root_near
  exact ⟨L,hL,FlatBox.witness P weightId weight_read L h.le⟩

end CFMPA.B175
