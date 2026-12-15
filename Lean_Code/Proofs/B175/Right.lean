import Lean_Code.Proofs.B175.Fiber
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
private theorem checkRight_0_4 : RangeOK checkRight 0 4 :=
  scan_sound (p:=checkRight) (start:=0) (size:=4) (by decide +kernel)

private theorem checkRight_4_6 : RangeOK checkRight 4 6 :=
  scan_sound (p:=checkRight) (start:=4) (size:=2) (by decide +kernel)

private theorem checkRight_6_9 : RangeOK checkRight 6 9 :=
  scan_sound (p:=checkRight) (start:=6) (size:=3) (by decide +kernel)

private theorem checkRight_9_13 : RangeOK checkRight 9 13 :=
  scan_sound (p:=checkRight) (start:=9) (size:=4) (by decide +kernel)

private theorem checkRight_13_15 : RangeOK checkRight 13 15 :=
  scan_sound (p:=checkRight) (start:=13) (size:=2) (by decide +kernel)

private theorem checkRight_15_18 : RangeOK checkRight 15 18 :=
  scan_sound (p:=checkRight) (start:=15) (size:=3) (by decide +kernel)

private theorem checkRight_18_22 : RangeOK checkRight 18 22 :=
  scan_sound (p:=checkRight) (start:=18) (size:=4) (by decide +kernel)

private theorem checkRight_22_24 : RangeOK checkRight 22 24 :=
  scan_sound (p:=checkRight) (start:=22) (size:=2) (by decide +kernel)

private theorem checkRight_24_27 : RangeOK checkRight 24 27 :=
  scan_sound (p:=checkRight) (start:=24) (size:=3) (by decide +kernel)

private theorem checkRight_27_31 : RangeOK checkRight 27 31 :=
  scan_sound (p:=checkRight) (start:=27) (size:=4) (by decide +kernel)

private theorem checkRight_31_33 : RangeOK checkRight 31 33 :=
  scan_sound (p:=checkRight) (start:=31) (size:=2) (by decide +kernel)

private theorem checkRight_33_36 : RangeOK checkRight 33 36 :=
  scan_sound (p:=checkRight) (start:=33) (size:=3) (by decide +kernel)

private theorem checkRight_36_40 : RangeOK checkRight 36 40 :=
  scan_sound (p:=checkRight) (start:=36) (size:=4) (by decide +kernel)

private theorem checkRight_40_42 : RangeOK checkRight 40 42 :=
  scan_sound (p:=checkRight) (start:=40) (size:=2) (by decide +kernel)

private theorem checkRight_42_45 : RangeOK checkRight 42 45 :=
  scan_sound (p:=checkRight) (start:=42) (size:=3) (by decide +kernel)

private theorem checkRight_45_49 : RangeOK checkRight 45 49 :=
  scan_sound (p:=checkRight) (start:=45) (size:=4) (by decide +kernel)

private theorem checkRight_49_51 : RangeOK checkRight 49 51 :=
  scan_sound (p:=checkRight) (start:=49) (size:=2) (by decide +kernel)

private theorem checkRight_51_54 : RangeOK checkRight 51 54 :=
  scan_sound (p:=checkRight) (start:=51) (size:=3) (by decide +kernel)

private theorem checkRight_54_58 : RangeOK checkRight 54 58 :=
  scan_sound (p:=checkRight) (start:=54) (size:=4) (by decide +kernel)

private theorem checkRight_58_60 : RangeOK checkRight 58 60 :=
  scan_sound (p:=checkRight) (start:=58) (size:=2) (by decide +kernel)

private theorem checkRight_60_63 : RangeOK checkRight 60 63 :=
  scan_sound (p:=checkRight) (start:=60) (size:=3) (by decide +kernel)

private theorem checkRight_63_65 : RangeOK checkRight 63 65 :=
  scan_sound (p:=checkRight) (start:=63) (size:=2) (by decide +kernel)

private theorem checkRight_65_68 : RangeOK checkRight 65 68 :=
  scan_sound (p:=checkRight) (start:=65) (size:=3) (by decide +kernel)

private theorem checkRight_68_70 : RangeOK checkRight 68 70 :=
  scan_sound (p:=checkRight) (start:=68) (size:=2) (by decide +kernel)

private theorem checkRight_70_73 : RangeOK checkRight 70 73 :=
  scan_sound (p:=checkRight) (start:=70) (size:=3) (by decide +kernel)

private theorem checkRight_73_77 : RangeOK checkRight 73 77 :=
  scan_sound (p:=checkRight) (start:=73) (size:=4) (by decide +kernel)

private theorem checkRight_77_79 : RangeOK checkRight 77 79 :=
  scan_sound (p:=checkRight) (start:=77) (size:=2) (by decide +kernel)

private theorem checkRight_79_82 : RangeOK checkRight 79 82 :=
  scan_sound (p:=checkRight) (start:=79) (size:=3) (by decide +kernel)

private theorem checkRight_82_86 : RangeOK checkRight 82 86 :=
  scan_sound (p:=checkRight) (start:=82) (size:=4) (by decide +kernel)

private theorem checkRight_86_88 : RangeOK checkRight 86 88 :=
  scan_sound (p:=checkRight) (start:=86) (size:=2) (by decide +kernel)

private theorem checkRight_88_91 : RangeOK checkRight 88 91 :=
  scan_sound (p:=checkRight) (start:=88) (size:=3) (by decide +kernel)

private theorem checkRight_91_95 : RangeOK checkRight 91 95 :=
  scan_sound (p:=checkRight) (start:=91) (size:=4) (by decide +kernel)

private theorem checkRight_95_97 : RangeOK checkRight 95 97 :=
  scan_sound (p:=checkRight) (start:=95) (size:=2) (by decide +kernel)

private theorem checkRight_97_100 : RangeOK checkRight 97 100 :=
  scan_sound (p:=checkRight) (start:=97) (size:=3) (by decide +kernel)

private theorem checkRight_100_102 : RangeOK checkRight 100 102 :=
  scan_sound (p:=checkRight) (start:=100) (size:=2) (by decide +kernel)

private theorem checkRight_102_105 : RangeOK checkRight 102 105 :=
  scan_sound (p:=checkRight) (start:=102) (size:=3) (by decide +kernel)

private theorem checkRight_105_107 : RangeOK checkRight 105 107 :=
  scan_sound (p:=checkRight) (start:=105) (size:=2) (by decide +kernel)

private theorem checkRight_107_110 : RangeOK checkRight 107 110 :=
  scan_sound (p:=checkRight) (start:=107) (size:=3) (by decide +kernel)

private theorem checkRight_110_114 : RangeOK checkRight 110 114 :=
  scan_sound (p:=checkRight) (start:=110) (size:=4) (by decide +kernel)

private theorem checkRight_114_116 : RangeOK checkRight 114 116 :=
  scan_sound (p:=checkRight) (start:=114) (size:=2) (by decide +kernel)

private theorem checkRight_116_119 : RangeOK checkRight 116 119 :=
  scan_sound (p:=checkRight) (start:=116) (size:=3) (by decide +kernel)

private theorem checkRight_119_123 : RangeOK checkRight 119 123 :=
  scan_sound (p:=checkRight) (start:=119) (size:=4) (by decide +kernel)

private theorem checkRight_123_125 : RangeOK checkRight 123 125 :=
  scan_sound (p:=checkRight) (start:=123) (size:=2) (by decide +kernel)

private theorem checkRight_125_128 : RangeOK checkRight 125 128 :=
  scan_sound (p:=checkRight) (start:=125) (size:=3) (by decide +kernel)

private theorem checkRight_128_132 : RangeOK checkRight 128 132 :=
  scan_sound (p:=checkRight) (start:=128) (size:=4) (by decide +kernel)

private theorem checkRight_132_134 : RangeOK checkRight 132 134 :=
  scan_sound (p:=checkRight) (start:=132) (size:=2) (by decide +kernel)

private theorem checkRight_134_137 : RangeOK checkRight 134 137 :=
  scan_sound (p:=checkRight) (start:=134) (size:=3) (by decide +kernel)

private theorem checkRight_137_139 : RangeOK checkRight 137 139 :=
  scan_sound (p:=checkRight) (start:=137) (size:=2) (by decide +kernel)

private theorem checkRight_139_142 : RangeOK checkRight 139 142 :=
  scan_sound (p:=checkRight) (start:=139) (size:=3) (by decide +kernel)

private theorem checkRight_142_144 : RangeOK checkRight 142 144 :=
  scan_sound (p:=checkRight) (start:=142) (size:=2) (by decide +kernel)

private theorem checkRight_144_147 : RangeOK checkRight 144 147 :=
  scan_sound (p:=checkRight) (start:=144) (size:=3) (by decide +kernel)

theorem checkRight_ok : RangeOK checkRight 0 147 :=
  (glue (glue (glue (glue (glue checkRight_0_4 (glue checkRight_4_6 checkRight_6_9)) (glue checkRight_9_13 (glue checkRight_13_15 checkRight_15_18))) (glue (glue checkRight_18_22 (glue checkRight_22_24 checkRight_24_27)) (glue checkRight_27_31 (glue checkRight_31_33 checkRight_33_36)))) (glue (glue (glue checkRight_36_40 (glue checkRight_40_42 checkRight_42_45)) (glue checkRight_45_49 (glue checkRight_49_51 checkRight_51_54))) (glue (glue checkRight_54_58 (glue checkRight_58_60 checkRight_60_63)) (glue (glue checkRight_63_65 checkRight_65_68) (glue checkRight_68_70 checkRight_70_73))))) (glue (glue (glue (glue checkRight_73_77 (glue checkRight_77_79 checkRight_79_82)) (glue checkRight_82_86 (glue checkRight_86_88 checkRight_88_91))) (glue (glue checkRight_91_95 (glue checkRight_95_97 checkRight_97_100)) (glue (glue checkRight_100_102 checkRight_102_105) (glue checkRight_105_107 checkRight_107_110)))) (glue (glue (glue checkRight_110_114 (glue checkRight_114_116 checkRight_116_119)) (glue checkRight_119_123 (glue checkRight_123_125 checkRight_125_128))) (glue (glue checkRight_128_132 (glue checkRight_132_134 checkRight_134_137)) (glue (glue checkRight_137_139 checkRight_139_142) (glue checkRight_142_144 checkRight_144_147))))))

end CFMPA.B175
#print axioms CFMPA.B175.checkRight_ok
