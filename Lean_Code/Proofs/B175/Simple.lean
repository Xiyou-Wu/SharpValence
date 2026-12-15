import Lean_Code.Proofs.B175.Fiber

/-! No degree-six edge has two slots in one tetrahedron. Sheet numbers are
included, since some distinct edges can have the same weight. -/
namespace CFMPA.B175
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000

private def checkSimple (n : ℕ) : Bool :=
  let t : Tet := ⟨n % 175,Nat.mod_lt _ (by decide)⟩
  scan (fun i =>
    let k : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩
    if deg (proj (drop t) k) = 6 then scan (fun j =>
      let l : Fin 6 := ⟨j%6,Nat.mod_lt _ (by decide)⟩
      decide (tag (t,l) = tag (t,k) → l = k)) 0 6 else true) 0 6

private theorem checkSimple_0_21 : RangeOK checkSimple 0 21 :=
  scan_sound (p:=checkSimple) (start:=0) (size:=21) (by decide +kernel)

private theorem checkSimple_21_43 : RangeOK checkSimple 21 43 :=
  scan_sound (p:=checkSimple) (start:=21) (size:=22) (by decide +kernel)

private theorem checkSimple_43_65 : RangeOK checkSimple 43 65 :=
  scan_sound (p:=checkSimple) (start:=43) (size:=22) (by decide +kernel)

private theorem checkSimple_65_87 : RangeOK checkSimple 65 87 :=
  scan_sound (p:=checkSimple) (start:=65) (size:=22) (by decide +kernel)

private theorem checkSimple_87_109 : RangeOK checkSimple 87 109 :=
  scan_sound (p:=checkSimple) (start:=87) (size:=22) (by decide +kernel)

private theorem checkSimple_109_131 : RangeOK checkSimple 109 131 :=
  scan_sound (p:=checkSimple) (start:=109) (size:=22) (by decide +kernel)

private theorem checkSimple_131_153 : RangeOK checkSimple 131 153 :=
  scan_sound (p:=checkSimple) (start:=131) (size:=22) (by decide +kernel)

private theorem checkSimple_153_175 : RangeOK checkSimple 153 175 :=
  scan_sound (p:=checkSimple) (start:=153) (size:=22) (by decide +kernel)

private theorem simpleOK : RangeOK checkSimple 0 175 :=
  (glue (glue (glue checkSimple_0_21 checkSimple_21_43) (glue checkSimple_43_65 checkSimple_65_87)) (glue (glue checkSimple_87_109 checkSimple_109_131) (glue checkSimple_131_153 checkSimple_153_175)))

theorem simple_slot (t : Tet) (i j : Fin 6) (hd : deg (proj (drop t) i) = 6)
    (h : tag (t,j) = tag (t,i)) : j = i := by
  have H := simpleOK t.val (Nat.zero_le _) t.isLt
  unfold checkSimple at H
  simp only [Nat.mod_eq_of_lt t.isLt,Fin.eta] at H
  have K := scan_sound H i.val (Nat.zero_le _) i.isLt
  simp only [Nat.mod_eq_of_lt i.isLt,Fin.eta] at K
  rw [if_pos hd] at K
  have L := scan_sound K j.val (Nat.zero_le _) j.isLt
  simp only [Nat.mod_eq_of_lt j.isLt,Fin.eta] at L
  exact of_decide_eq_true L h

end CFMPA.B175
