import FQHEResearch.ChargedB06D37Data
import FQHEResearch.ChargedB06Batch

/-! Verification in bounded batches. Every original derivative row is
checked on the integer basis. The first 1149 rows also witness
the complementary square minor modulo 199. -/

namespace FQHEResearch.ChargedB06.D37

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem columns_ok : columns.check 8 10 37 0 = true := by decide +kernel
theorem rows_ok : targets.check 8 10 36 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 1151 = true := by decide +kernel
theorem free_ok : run data.free 0 2 = true := by decide +kernel
private theorem rows0to80 : run data.fast 0 80 = true := by decide +kernel
private theorem rows80to160 : run data.fast 80 80 = true := by decide +kernel
private theorem first160 : run data.fast 0 160 = true := run_join (n := 80) (m := 80) rows0to80 rows80to160
private theorem rows160to240 : run data.fast 160 80 = true := by decide +kernel
private theorem first240 : run data.fast 0 240 = true := run_join (n := 160) (m := 80) first160 rows160to240
private theorem rows240to320 : run data.fast 240 80 = true := by decide +kernel
private theorem first320 : run data.fast 0 320 = true := run_join (n := 240) (m := 80) first240 rows240to320
private theorem rows320to400 : run data.fast 320 80 = true := by decide +kernel
private theorem first400 : run data.fast 0 400 = true := run_join (n := 320) (m := 80) first320 rows320to400
private theorem rows400to480 : run data.fast 400 80 = true := by decide +kernel
private theorem first480 : run data.fast 0 480 = true := run_join (n := 400) (m := 80) first400 rows400to480
private theorem rows480to560 : run data.fast 480 80 = true := by decide +kernel
private theorem first560 : run data.fast 0 560 = true := run_join (n := 480) (m := 80) first480 rows480to560
private theorem rows560to640 : run data.fast 560 80 = true := by decide +kernel
private theorem first640 : run data.fast 0 640 = true := run_join (n := 560) (m := 80) first560 rows560to640
private theorem rows640to720 : run data.fast 640 80 = true := by decide +kernel
private theorem first720 : run data.fast 0 720 = true := run_join (n := 640) (m := 80) first640 rows640to720
private theorem rows720to800 : run data.fast 720 80 = true := by decide +kernel
private theorem first800 : run data.fast 0 800 = true := run_join (n := 720) (m := 80) first720 rows720to800
private theorem rows800to871 : run data.fast 800 71 = true := by decide +kernel
private theorem first871 : run data.fast 0 871 = true := run_join (n := 800) (m := 71) first800 rows800to871
private theorem rows871to909 : run data.fast 871 38 = true := by decide +kernel
private theorem first909 : run data.fast 0 909 = true := run_join (n := 871) (m := 38) first871 rows871to909
private theorem rows909to956 : run data.fast 909 47 = true := by decide +kernel
private theorem first956 : run data.fast 0 956 = true := run_join (n := 909) (m := 47) first909 rows909to956
private theorem rows956to988 : run data.fast 956 32 = true := by decide +kernel
private theorem first988 : run data.fast 0 988 = true := run_join (n := 956) (m := 32) first956 rows956to988
private theorem rows988to1011 : run data.fast 988 23 = true := by decide +kernel
private theorem first1011 : run data.fast 0 1011 = true := run_join (n := 988) (m := 23) first988 rows988to1011
private theorem rows1011to1028 : run data.fast 1011 17 = true := by decide +kernel
private theorem first1028 : run data.fast 0 1028 = true := run_join (n := 1011) (m := 17) first1011 rows1011to1028
private theorem rows1028to1044 : run data.fast 1028 16 = true := by decide +kernel
private theorem first1044 : run data.fast 0 1044 = true := run_join (n := 1028) (m := 16) first1028 rows1028to1044
private theorem rows1044to1057 : run data.fast 1044 13 = true := by decide +kernel
private theorem first1057 : run data.fast 0 1057 = true := run_join (n := 1044) (m := 13) first1044 rows1044to1057
private theorem rows1057to1070 : run data.fast 1057 13 = true := by decide +kernel
private theorem first1070 : run data.fast 0 1070 = true := run_join (n := 1057) (m := 13) first1057 rows1057to1070
private theorem rows1070to1082 : run data.fast 1070 12 = true := by decide +kernel
private theorem first1082 : run data.fast 0 1082 = true := run_join (n := 1070) (m := 12) first1070 rows1070to1082
private theorem rows1082to1091 : run data.fast 1082 9 = true := by decide +kernel
private theorem first1091 : run data.fast 0 1091 = true := run_join (n := 1082) (m := 9) first1082 rows1082to1091
private theorem rows1091to1100 : run data.fast 1091 9 = true := by decide +kernel
private theorem first1100 : run data.fast 0 1100 = true := run_join (n := 1091) (m := 9) first1091 rows1091to1100
private theorem rows1100to1112 : run data.fast 1100 12 = true := by decide +kernel
private theorem first1112 : run data.fast 0 1112 = true := run_join (n := 1100) (m := 12) first1100 rows1100to1112
private theorem rows1112to1123 : run data.fast 1112 11 = true := by decide +kernel
private theorem first1123 : run data.fast 0 1123 = true := run_join (n := 1112) (m := 11) first1112 rows1112to1123
private theorem rows1123to1133 : run data.fast 1123 10 = true := by decide +kernel
private theorem first1133 : run data.fast 0 1133 = true := run_join (n := 1123) (m := 10) first1123 rows1123to1133
private theorem rows1133to1143 : run data.fast 1133 10 = true := by decide +kernel
private theorem first1143 : run data.fast 0 1143 = true := run_join (n := 1133) (m := 10) first1133 rows1133to1143
private theorem rows1143to1181 : run data.fast 1143 38 = true := by decide +kernel
private theorem first1181 : run data.fast 0 1181 = true := run_join (n := 1143) (m := 38) first1143 rows1143to1181

theorem equations : run data.test 0 1181 = true := by rw [← data.fast_eq]; exact first1181

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.ChargedB06.D37
