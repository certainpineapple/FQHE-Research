import FQHEResearch.ChargedB06D36Data
import FQHEResearch.ChargedB06Batch

/-! Verification in bounded batches. Every original derivative row is
checked on the integer basis. The first 1026 rows also witness
the complementary square minor modulo 199. -/

namespace FQHEResearch.ChargedB06.D36

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem columns_ok : columns.check 8 10 36 0 = true := by decide +kernel
theorem rows_ok : targets.check 8 10 35 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 1030 = true := by decide +kernel
theorem free_ok : run data.free 0 4 = true := by decide +kernel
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
private theorem rows720to793 : run data.fast 720 73 = true := by decide +kernel
private theorem first793 : run data.fast 0 793 = true := run_join (n := 720) (m := 73) first720 rows720to793
private theorem rows793to849 : run data.fast 793 56 = true := by decide +kernel
private theorem first849 : run data.fast 0 849 = true := run_join (n := 793) (m := 56) first793 rows793to849
private theorem rows849to877 : run data.fast 849 28 = true := by decide +kernel
private theorem first877 : run data.fast 0 877 = true := run_join (n := 849) (m := 28) first849 rows849to877
private theorem rows877to914 : run data.fast 877 37 = true := by decide +kernel
private theorem first914 : run data.fast 0 914 = true := run_join (n := 877) (m := 37) first877 rows877to914
private theorem rows914to942 : run data.fast 914 28 = true := by decide +kernel
private theorem first942 : run data.fast 0 942 = true := run_join (n := 914) (m := 28) first914 rows914to942
private theorem rows942to962 : run data.fast 942 20 = true := by decide +kernel
private theorem first962 : run data.fast 0 962 = true := run_join (n := 942) (m := 20) first942 rows942to962
private theorem rows962to976 : run data.fast 962 14 = true := by decide +kernel
private theorem first976 : run data.fast 0 976 = true := run_join (n := 962) (m := 14) first962 rows962to976
private theorem rows976to989 : run data.fast 976 13 = true := by decide +kernel
private theorem first989 : run data.fast 0 989 = true := run_join (n := 976) (m := 13) first976 rows976to989
private theorem rows989to1004 : run data.fast 989 15 = true := by decide +kernel
private theorem first1004 : run data.fast 0 1004 = true := run_join (n := 989) (m := 15) first989 rows989to1004
private theorem rows1004to1015 : run data.fast 1004 11 = true := by decide +kernel
private theorem first1015 : run data.fast 0 1015 = true := run_join (n := 1004) (m := 11) first1004 rows1004to1015
private theorem rows1015to1025 : run data.fast 1015 10 = true := by decide +kernel
private theorem first1025 : run data.fast 0 1025 = true := run_join (n := 1015) (m := 10) first1015 rows1015to1025
private theorem rows1025to1052 : run data.fast 1025 27 = true := by decide +kernel
private theorem first1052 : run data.fast 0 1052 = true := run_join (n := 1025) (m := 27) first1025 rows1025to1052

theorem equations : run data.test 0 1052 = true := by rw [← data.fast_eq]; exact first1052

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.ChargedB06.D36
