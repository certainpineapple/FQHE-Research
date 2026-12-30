import FQHEResearch.ChargedB06D39Data
import FQHEResearch.ChargedB06Batch

/-! Verification in bounded batches. Every original derivative row is
checked on the integer basis. The first 1344 rows also witness
the complementary square minor modulo 199. -/

namespace FQHEResearch.ChargedB06.D39

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem columns_ok : columns.check 8 10 39 0 = true := by decide +kernel
theorem rows_ok : targets.check 8 10 38 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 1346 = true := by decide +kernel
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
private theorem rows800to880 : run data.fast 800 80 = true := by decide +kernel
private theorem first880 : run data.fast 0 880 = true := run_join (n := 800) (m := 80) first800 rows800to880
private theorem rows880to960 : run data.fast 880 80 = true := by decide +kernel
private theorem first960 : run data.fast 0 960 = true := run_join (n := 880) (m := 80) first880 rows880to960
private theorem rows960to1025 : run data.fast 960 65 = true := by decide +kernel
private theorem first1025 : run data.fast 0 1025 = true := run_join (n := 960) (m := 65) first960 rows960to1025
private theorem rows1025to1056 : run data.fast 1025 31 = true := by decide +kernel
private theorem first1056 : run data.fast 0 1056 = true := run_join (n := 1025) (m := 31) first1025 rows1025to1056
private theorem rows1056to1074 : run data.fast 1056 18 = true := by decide +kernel
private theorem first1074 : run data.fast 0 1074 = true := run_join (n := 1056) (m := 18) first1056 rows1056to1074
private theorem rows1074to1096 : run data.fast 1074 22 = true := by decide +kernel
private theorem first1096 : run data.fast 0 1096 = true := run_join (n := 1074) (m := 22) first1074 rows1074to1096
private theorem rows1096to1116 : run data.fast 1096 20 = true := by decide +kernel
private theorem first1116 : run data.fast 0 1116 = true := run_join (n := 1096) (m := 20) first1096 rows1096to1116
private theorem rows1116to1138 : run data.fast 1116 22 = true := by decide +kernel
private theorem first1138 : run data.fast 0 1138 = true := run_join (n := 1116) (m := 22) first1116 rows1116to1138
private theorem rows1138to1156 : run data.fast 1138 18 = true := by decide +kernel
private theorem first1156 : run data.fast 0 1156 = true := run_join (n := 1138) (m := 18) first1138 rows1138to1156
private theorem rows1156to1175 : run data.fast 1156 19 = true := by decide +kernel
private theorem first1175 : run data.fast 0 1175 = true := run_join (n := 1156) (m := 19) first1156 rows1156to1175
private theorem rows1175to1187 : run data.fast 1175 12 = true := by decide +kernel
private theorem first1187 : run data.fast 0 1187 = true := run_join (n := 1175) (m := 12) first1175 rows1175to1187
private theorem rows1187to1195 : run data.fast 1187 8 = true := by decide +kernel
private theorem first1195 : run data.fast 0 1195 = true := run_join (n := 1187) (m := 8) first1187 rows1187to1195
private theorem rows1195to1206 : run data.fast 1195 11 = true := by decide +kernel
private theorem first1206 : run data.fast 0 1206 = true := run_join (n := 1195) (m := 11) first1195 rows1195to1206
private theorem rows1206to1218 : run data.fast 1206 12 = true := by decide +kernel
private theorem first1218 : run data.fast 0 1218 = true := run_join (n := 1206) (m := 12) first1206 rows1206to1218
private theorem rows1218to1228 : run data.fast 1218 10 = true := by decide +kernel
private theorem first1228 : run data.fast 0 1228 = true := run_join (n := 1218) (m := 10) first1218 rows1218to1228
private theorem rows1228to1238 : run data.fast 1228 10 = true := by decide +kernel
private theorem first1238 : run data.fast 0 1238 = true := run_join (n := 1228) (m := 10) first1228 rows1228to1238
private theorem rows1238to1247 : run data.fast 1238 9 = true := by decide +kernel
private theorem first1247 : run data.fast 0 1247 = true := run_join (n := 1238) (m := 9) first1238 rows1238to1247
private theorem rows1247to1254 : run data.fast 1247 7 = true := by decide +kernel
private theorem first1254 : run data.fast 0 1254 = true := run_join (n := 1247) (m := 7) first1247 rows1247to1254
private theorem rows1254to1261 : run data.fast 1254 7 = true := by decide +kernel
private theorem first1261 : run data.fast 0 1261 = true := run_join (n := 1254) (m := 7) first1254 rows1254to1261
private theorem rows1261to1268 : run data.fast 1261 7 = true := by decide +kernel
private theorem first1268 : run data.fast 0 1268 = true := run_join (n := 1261) (m := 7) first1261 rows1261to1268
private theorem rows1268to1274 : run data.fast 1268 6 = true := by decide +kernel
private theorem first1274 : run data.fast 0 1274 = true := run_join (n := 1268) (m := 6) first1268 rows1268to1274
private theorem rows1274to1280 : run data.fast 1274 6 = true := by decide +kernel
private theorem first1280 : run data.fast 0 1280 = true := run_join (n := 1274) (m := 6) first1274 rows1274to1280
private theorem rows1280to1286 : run data.fast 1280 6 = true := by decide +kernel
private theorem first1286 : run data.fast 0 1286 = true := run_join (n := 1280) (m := 6) first1280 rows1280to1286
private theorem rows1286to1292 : run data.fast 1286 6 = true := by decide +kernel
private theorem first1292 : run data.fast 0 1292 = true := run_join (n := 1286) (m := 6) first1286 rows1286to1292
private theorem rows1292to1297 : run data.fast 1292 5 = true := by decide +kernel
private theorem first1297 : run data.fast 0 1297 = true := run_join (n := 1292) (m := 5) first1292 rows1292to1297
private theorem rows1297to1302 : run data.fast 1297 5 = true := by decide +kernel
private theorem first1302 : run data.fast 0 1302 = true := run_join (n := 1297) (m := 5) first1297 rows1297to1302
private theorem rows1302to1308 : run data.fast 1302 6 = true := by decide +kernel
private theorem first1308 : run data.fast 0 1308 = true := run_join (n := 1302) (m := 6) first1302 rows1302to1308
private theorem rows1308to1313 : run data.fast 1308 5 = true := by decide +kernel
private theorem first1313 : run data.fast 0 1313 = true := run_join (n := 1308) (m := 5) first1308 rows1308to1313
private theorem rows1313to1319 : run data.fast 1313 6 = true := by decide +kernel
private theorem first1319 : run data.fast 0 1319 = true := run_join (n := 1313) (m := 6) first1313 rows1313to1319
private theorem rows1319to1325 : run data.fast 1319 6 = true := by decide +kernel
private theorem first1325 : run data.fast 0 1325 = true := run_join (n := 1319) (m := 6) first1319 rows1319to1325
private theorem rows1325to1331 : run data.fast 1325 6 = true := by decide +kernel
private theorem first1331 : run data.fast 0 1331 = true := run_join (n := 1325) (m := 6) first1325 rows1325to1331
private theorem rows1331to1338 : run data.fast 1331 7 = true := by decide +kernel
private theorem first1338 : run data.fast 0 1338 = true := run_join (n := 1331) (m := 7) first1331 rows1331to1338
private theorem rows1338to1377 : run data.fast 1338 39 = true := by decide +kernel
private theorem first1377 : run data.fast 0 1377 = true := run_join (n := 1338) (m := 39) first1338 rows1338to1377

theorem equations : run data.test 0 1377 = true := by rw [← data.fast_eq]; exact first1377

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.ChargedB06.D39
