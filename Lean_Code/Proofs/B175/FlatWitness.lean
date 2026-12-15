import Lean_Code.Proofs.FlatBox
import Lean_Code.Proofs.B175.Center
import Lean_Code.Proofs.B175.Tables

namespace CFMPA.B175.FlatBox
open CFMPA.FlatBox CFMP7.Gram Real Set
theorem flat {a b c d e f : ℝ} (ha : a ∈ Icc 3.47614 3.47615)
    (hb : b ∈ Icc 1 1.235) (hc : c ∈ Icc 1 1.235)
    (hd : d ∈ Icc 1 1.235) (he : e ∈ Icc 1 1.235) (hf : 3.47614 ≤ f) :
    angle a b c d e f = π := by
  have ha' : 1 ≤ a := by linarith [ha.1]
  have hb' := hb.1
  have hc' := hc.1
  have hd' := hd.1
  have he' := he.1
  have hr : face a b d ≤ face 3.47615 1.235 1.235 := by
    unfold face
    gcongr <;> first | exact ha.2 | exact hb.2 | exact hd.2
  have hs : face a c e ≤ face 3.47615 1.235 1.235 := by
    unfold face
    gcongr <;> first | exact ha.2 | exact hc.2 | exact he.2
  have hn : num a b c d e f ≤
      1.235*1.235+1.235*1.235+3.47615*(1.235*1.235+1.235*1.235)-
      (3.47614^2-1)*3.47614 := by
    unfold num
    have hf' : 0 ≤ f := by linarith
    have hq : 0 ≤ a^2-1 := by nlinarith
    gcongr <;> first | exact ha.1 | exact ha.2 | exact hb.2 | exact hc.2 | exact hd.2 | exact he.2
  have hp := face_pos ha' hb' hd'
  have ht := face_pos ha' hc' he'
  have hu := mul_le_mul hr hs ht.le (hp.le.trans hr)
  have hw : √(face a b d * face a c e) ≤ 24.8 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,hu.trans (by norm_num [face])⟩
  apply Real.arccos_of_le_neg_one
  rw [div_le_iff₀ (sqrt_pos.mpr (mul_pos hp ht))]
  linarith only [hn,hw]


open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.B175 Real Set

theorem cosh_center {x : ℝ} (i : Fin 147) (h : |x - C0 i| ≤ 1/10^8) :
    1 < cosh x ∧ cosh x ≤ 28 ∧ |cosh x - (X i:ℝ)/10^40| ≤ 1/10^6 := by
  rw [← cosh_C0]
  exact cosh_box (C0_box i) h

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open CFMPA.B175 (drop proj)
abbrev test (i : Fin 6) := proj (drop 174) i

theorem test_0 : X (test 0) = 34761435871262182921699341999317661887801 := by decide +kernel

theorem test_1 : X (test 1) = 12349890104600572623091227838664472497636 := by decide +kernel

theorem test_2 : X (test 2) = 12349890104600572623091227838664472497636 := by decide +kernel

theorem test_3 : X (test 3) = 12349890104600572623091227838664472497636 := by decide +kernel

theorem test_4 : X (test 4) = 12349890104600572623091227838664472497636 := by decide +kernel

theorem test_5 : X (test 5) = 34761435871262182921699341999317661887801 := by decide +kernel

theorem witness (P : Pairing (Fin 175)) [Fintype (Spec.Edge P)] (w : Spec.Edge P → Fin 147)
    (hw : ∀ t i, w (read P (t,i)) = proj (drop t) i) (U : Spec.Edge P → ℝ)
    (h : ‖U - C0 ∘ w‖ ≤ 1/10^8) :
    ∃ s, dihedral P (Real.cosh ∘ U) s ∉ Set.Ioo 0 π := by
  let val (i : Fin 6) := U (read P (174,i))
  have box (i : Fin 6) : 1 < cosh (val i) ∧ cosh (val i) ≤ 28 ∧
      |cosh (val i) - (X (test i):ℝ)/10^40| ≤ 1/10^6 := by
    apply cosh_center
    have hu := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^8)).mp h (read P (174,i))
    rw [Pi.sub_apply,Function.comp_apply,hw,Real.norm_eq_abs] at hu
    exact hu
  refine ⟨(174,0),?_⟩
  change Gram.angle (cosh (val 0)) (cosh (val 1)) (cosh (val 2))
    (cosh (val 3)) (cosh (val 4)) (cosh (val 5)) ∉ Ioo 0 π
  have ha := box 0
  have hb := box 1
  have hc := box 2
  have hd := box 3
  have he := box 4
  have hf := box 5
  norm_num only [test_0,test_1,test_2,test_3,test_4,test_5,abs_le,Nat.cast_ofNat] at ha hb hc hd he hf
  have e := flat (a := cosh (val 0)) (b := cosh (val 1)) (c := cosh (val 2))
      (d := cosh (val 3)) (e := cosh (val 4)) (f := cosh (val 5))
      (by constructor <;> linarith only [ha]) (by constructor <;> linarith only [hb])
      (by constructor <;> linarith only [hc]) (by constructor <;> linarith only [hd])
      (by constructor <;> linarith only [he]) (by linarith only [hf])
  rw [e]
  exact fun H => (lt_irrefl _ H.2)

end CFMPA.B175.FlatBox
