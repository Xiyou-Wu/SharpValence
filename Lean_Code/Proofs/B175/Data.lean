import Lean_Code.Proofs.B175.Raw
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
private theorem checkFace_0_43 : RangeOK checkFace 0 43 :=
  scan_sound (p:=checkFace) (start:=0) (size:=43) (by decide +kernel)

private theorem checkFace_43_87 : RangeOK checkFace 43 87 :=
  scan_sound (p:=checkFace) (start:=43) (size:=44) (by decide +kernel)

private theorem checkFace_87_131 : RangeOK checkFace 87 131 :=
  scan_sound (p:=checkFace) (start:=87) (size:=44) (by decide +kernel)

private theorem checkFace_131_175 : RangeOK checkFace 131 175 :=
  scan_sound (p:=checkFace) (start:=131) (size:=44) (by decide +kernel)

private theorem checkFace_175_218 : RangeOK checkFace 175 218 :=
  scan_sound (p:=checkFace) (start:=175) (size:=43) (by decide +kernel)

private theorem checkFace_218_262 : RangeOK checkFace 218 262 :=
  scan_sound (p:=checkFace) (start:=218) (size:=44) (by decide +kernel)

private theorem checkFace_262_306 : RangeOK checkFace 262 306 :=
  scan_sound (p:=checkFace) (start:=262) (size:=44) (by decide +kernel)

private theorem checkFace_306_350 : RangeOK checkFace 306 350 :=
  scan_sound (p:=checkFace) (start:=306) (size:=44) (by decide +kernel)

private theorem checkFace_350_393 : RangeOK checkFace 350 393 :=
  scan_sound (p:=checkFace) (start:=350) (size:=43) (by decide +kernel)

private theorem checkFace_393_437 : RangeOK checkFace 393 437 :=
  scan_sound (p:=checkFace) (start:=393) (size:=44) (by decide +kernel)

private theorem checkFace_437_481 : RangeOK checkFace 437 481 :=
  scan_sound (p:=checkFace) (start:=437) (size:=44) (by decide +kernel)

private theorem checkFace_481_525 : RangeOK checkFace 481 525 :=
  scan_sound (p:=checkFace) (start:=481) (size:=44) (by decide +kernel)

private theorem checkFace_525_568 : RangeOK checkFace 525 568 :=
  scan_sound (p:=checkFace) (start:=525) (size:=43) (by decide +kernel)

private theorem checkFace_568_612 : RangeOK checkFace 568 612 :=
  scan_sound (p:=checkFace) (start:=568) (size:=44) (by decide +kernel)

private theorem checkFace_612_656 : RangeOK checkFace 612 656 :=
  scan_sound (p:=checkFace) (start:=612) (size:=44) (by decide +kernel)

private theorem checkFace_656_700 : RangeOK checkFace 656 700 :=
  scan_sound (p:=checkFace) (start:=656) (size:=44) (by decide +kernel)

theorem checkFace_ok : RangeOK checkFace 0 700 :=
  (glue (glue (glue (glue checkFace_0_43 checkFace_43_87) (glue checkFace_87_131 checkFace_131_175)) (glue (glue checkFace_175_218 checkFace_218_262) (glue checkFace_262_306 checkFace_306_350))) (glue (glue (glue checkFace_350_393 checkFace_393_437) (glue checkFace_437_481 checkFace_481_525)) (glue (glue checkFace_525_568 checkFace_568_612) (glue checkFace_612_656 checkFace_656_700))))

theorem valid (t : Tet) (i : Idx) :
    mate t i ≠ t ∧ mate (mate t i) (act (code t i) i) = t ∧
    code (mate t i) (act (code t i) i) = inv (code t i) := by
  have H := checkFace_ok (4*t.val+i.val) (Nat.zero_le _) (by omega)
  unfold checkFace at H
  have a : (⟨((4*t.val+i.val)/4)%175, Nat.mod_lt _ (by decide)⟩ : Tet) = t := Fin.ext (by dsimp; omega)
  have b : (⟨(4*t.val+i.val)%4, Nat.mod_lt _ (by decide)⟩ : Idx) = i := Fin.ext (by dsimp; omega)
  rw [a,b] at H
  exact of_decide_eq_true H

def P : Pairing Tet where
  mate := mate
  label t i := oddLabel (code t i)
  reverse t i := (valid t i).2.1
  invLabel t i := by
    change oddLabel (code (mate t i) (act (code t i) i)) = _
    rw [(valid t i).2.2,odd_inv]
  free t i := Or.inl (valid t i).1

theorem oriented : Orientable P := by
  apply (orientable_iff_faceSigns P).mpr
  exact ⟨fun _ => 1, fun t i => (one_mul _).trans (odd_sign (code t i))⟩

end CFMPA.B175
#print axioms CFMPA.B175.oriented
