import FQHEResearch.ChargedB06D40Data
import FQHEResearch.ChargedB06Batch

/-! Verification in bounded batches. Every original derivative row is
checked on the integer basis. The first 1391 rows also witness
the complementary square minor modulo 199. -/

namespace FQHEResearch.ChargedB06.D40

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem columns_ok : columns.check 8 10 40 0 = true := by decide +kernel
theorem rows_ok : targets.check 8 10 39 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 1395 = true := by decide +kernel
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
private theorem rows720to800 : run data.fast 720 80 = true := by decide +kernel
private theorem first800 : run data.fast 0 800 = true := run_join (n := 720) (m := 80) first720 rows720to800
private theorem rows800to880 : run data.fast 800 80 = true := by decide +kernel
private theorem first880 : run data.fast 0 880 = true := run_join (n := 800) (m := 80) first800 rows800to880
private theorem rows880to960 : run data.fast 880 80 = true := by decide +kernel
private theorem first960 : run data.fast 0 960 = true := run_join (n := 880) (m := 80) first880 rows880to960
private theorem rows960to1034 : run data.fast 960 74 = true := by decide +kernel
private theorem first1034 : run data.fast 0 1034 = true := run_join (n := 960) (m := 74) first960 rows960to1034
private theorem rows1034to1084 : run data.fast 1034 50 = true := by decide +kernel
private theorem first1084 : run data.fast 0 1084 = true := run_join (n := 1034) (m := 50) first1034 rows1034to1084
private theorem rows1084to1114 : run data.fast 1084 30 = true := by decide +kernel
private theorem first1114 : run data.fast 0 1114 = true := run_join (n := 1084) (m := 30) first1084 rows1084to1114
private theorem rows1114to1141 : run data.fast 1114 27 = true := by decide +kernel
private theorem first1141 : run data.fast 0 1141 = true := run_join (n := 1114) (m := 27) first1114 rows1114to1141
private theorem rows1141to1159 : run data.fast 1141 18 = true := by decide +kernel
private theorem first1159 : run data.fast 0 1159 = true := run_join (n := 1141) (m := 18) first1141 rows1141to1159
private theorem rows1159to1171 : run data.fast 1159 12 = true := by decide +kernel
private theorem first1171 : run data.fast 0 1171 = true := run_join (n := 1159) (m := 12) first1159 rows1159to1171
private theorem rows1171to1180 : run data.fast 1171 9 = true := by decide +kernel
private theorem first1180 : run data.fast 0 1180 = true := run_join (n := 1171) (m := 9) first1171 rows1171to1180
private theorem rows1180to1191 : run data.fast 1180 11 = true := by decide +kernel
private theorem first1191 : run data.fast 0 1191 = true := run_join (n := 1180) (m := 11) first1180 rows1180to1191
private theorem rows1191to1204 : run data.fast 1191 13 = true := by decide +kernel
private theorem first1204 : run data.fast 0 1204 = true := run_join (n := 1191) (m := 13) first1191 rows1191to1204
private theorem rows1204to1214 : run data.fast 1204 10 = true := by decide +kernel
private theorem first1214 : run data.fast 0 1214 = true := run_join (n := 1204) (m := 10) first1204 rows1204to1214
private theorem rows1214to1223 : run data.fast 1214 9 = true := by decide +kernel
private theorem first1223 : run data.fast 0 1223 = true := run_join (n := 1214) (m := 9) first1214 rows1214to1223
private theorem rows1223to1231 : run data.fast 1223 8 = true := by decide +kernel
private theorem first1231 : run data.fast 0 1231 = true := run_join (n := 1223) (m := 8) first1223 rows1223to1231
private theorem rows1231to1239 : run data.fast 1231 8 = true := by decide +kernel
private theorem first1239 : run data.fast 0 1239 = true := run_join (n := 1231) (m := 8) first1231 rows1231to1239
private theorem rows1239to1246 : run data.fast 1239 7 = true := by decide +kernel
private theorem first1246 : run data.fast 0 1246 = true := run_join (n := 1239) (m := 7) first1239 rows1239to1246
private theorem rows1246to1253 : run data.fast 1246 7 = true := by decide +kernel
private theorem first1253 : run data.fast 0 1253 = true := run_join (n := 1246) (m := 7) first1246 rows1246to1253
private theorem rows1253to1260 : run data.fast 1253 7 = true := by decide +kernel
private theorem first1260 : run data.fast 0 1260 = true := run_join (n := 1253) (m := 7) first1253 rows1253to1260
private theorem rows1260to1269 : run data.fast 1260 9 = true := by decide +kernel
private theorem first1269 : run data.fast 0 1269 = true := run_join (n := 1260) (m := 9) first1260 rows1260to1269
private theorem rows1269to1276 : run data.fast 1269 7 = true := by decide +kernel
private theorem first1276 : run data.fast 0 1276 = true := run_join (n := 1269) (m := 7) first1269 rows1269to1276
private theorem rows1276to1282 : run data.fast 1276 6 = true := by decide +kernel
private theorem first1282 : run data.fast 0 1282 = true := run_join (n := 1276) (m := 6) first1276 rows1276to1282
private theorem rows1282to1288 : run data.fast 1282 6 = true := by decide +kernel
private theorem first1288 : run data.fast 0 1288 = true := run_join (n := 1282) (m := 6) first1282 rows1282to1288
private theorem rows1288to1293 : run data.fast 1288 5 = true := by decide +kernel
private theorem first1293 : run data.fast 0 1293 = true := run_join (n := 1288) (m := 5) first1288 rows1288to1293
private theorem rows1293to1297 : run data.fast 1293 4 = true := by decide +kernel
private theorem first1297 : run data.fast 0 1297 = true := run_join (n := 1293) (m := 4) first1293 rows1293to1297
private theorem rows1297to1301 : run data.fast 1297 4 = true := by decide +kernel
private theorem first1301 : run data.fast 0 1301 = true := run_join (n := 1297) (m := 4) first1297 rows1297to1301
private theorem rows1301to1306 : run data.fast 1301 5 = true := by decide +kernel
private theorem first1306 : run data.fast 0 1306 = true := run_join (n := 1301) (m := 5) first1301 rows1301to1306
private theorem rows1306to1311 : run data.fast 1306 5 = true := by decide +kernel
private theorem first1311 : run data.fast 0 1311 = true := run_join (n := 1306) (m := 5) first1306 rows1306to1311
private theorem rows1311to1316 : run data.fast 1311 5 = true := by decide +kernel
private theorem first1316 : run data.fast 0 1316 = true := run_join (n := 1311) (m := 5) first1311 rows1311to1316
private theorem rows1316to1320 : run data.fast 1316 4 = true := by decide +kernel
private theorem first1320 : run data.fast 0 1320 = true := run_join (n := 1316) (m := 4) first1316 rows1316to1320
private theorem rows1320to1326 : run data.fast 1320 6 = true := by decide +kernel
private theorem first1326 : run data.fast 0 1326 = true := run_join (n := 1320) (m := 6) first1320 rows1320to1326
private theorem rows1326to1331 : run data.fast 1326 5 = true := by decide +kernel
private theorem first1331 : run data.fast 0 1331 = true := run_join (n := 1326) (m := 5) first1326 rows1326to1331
private theorem rows1331to1336 : run data.fast 1331 5 = true := by decide +kernel
private theorem first1336 : run data.fast 0 1336 = true := run_join (n := 1331) (m := 5) first1331 rows1331to1336
private theorem rows1336to1340 : run data.fast 1336 4 = true := by decide +kernel
private theorem first1340 : run data.fast 0 1340 = true := run_join (n := 1336) (m := 4) first1336 rows1336to1340
private theorem rows1340to1344 : run data.fast 1340 4 = true := by decide +kernel
private theorem first1344 : run data.fast 0 1344 = true := run_join (n := 1340) (m := 4) first1340 rows1340to1344
private theorem rows1344to1347 : run data.fast 1344 3 = true := by decide +kernel
private theorem first1347 : run data.fast 0 1347 = true := run_join (n := 1344) (m := 3) first1344 rows1344to1347
private theorem rows1347to1351 : run data.fast 1347 4 = true := by decide +kernel
private theorem first1351 : run data.fast 0 1351 = true := run_join (n := 1347) (m := 4) first1347 rows1347to1351
private theorem rows1351to1355 : run data.fast 1351 4 = true := by decide +kernel
private theorem first1355 : run data.fast 0 1355 = true := run_join (n := 1351) (m := 4) first1351 rows1351to1355
private theorem rows1355to1359 : run data.fast 1355 4 = true := by decide +kernel
private theorem first1359 : run data.fast 0 1359 = true := run_join (n := 1355) (m := 4) first1355 rows1355to1359
private theorem rows1359to1362 : run data.fast 1359 3 = true := by decide +kernel
private theorem first1362 : run data.fast 0 1362 = true := run_join (n := 1359) (m := 3) first1359 rows1359to1362
private theorem rows1362to1365 : run data.fast 1362 3 = true := by decide +kernel
private theorem first1365 : run data.fast 0 1365 = true := run_join (n := 1362) (m := 3) first1362 rows1362to1365
private theorem rows1365to1369 : run data.fast 1365 4 = true := by decide +kernel
private theorem first1369 : run data.fast 0 1369 = true := run_join (n := 1365) (m := 4) first1365 rows1365to1369
private theorem rows1369to1373 : run data.fast 1369 4 = true := by decide +kernel
private theorem first1373 : run data.fast 0 1373 = true := run_join (n := 1369) (m := 4) first1369 rows1369to1373
private theorem rows1373to1377 : run data.fast 1373 4 = true := by decide +kernel
private theorem first1377 : run data.fast 0 1377 = true := run_join (n := 1373) (m := 4) first1373 rows1373to1377
private theorem rows1377to1381 : run data.fast 1377 4 = true := by decide +kernel
private theorem first1381 : run data.fast 0 1381 = true := run_join (n := 1377) (m := 4) first1377 rows1377to1381
private theorem rows1381to1385 : run data.fast 1381 4 = true := by decide +kernel
private theorem first1385 : run data.fast 0 1385 = true := run_join (n := 1381) (m := 4) first1381 rows1381to1385
private theorem rows1385to1388 : run data.fast 1385 3 = true := by decide +kernel
private theorem first1388 : run data.fast 0 1388 = true := run_join (n := 1385) (m := 3) first1385 rows1385to1388
private theorem rows1388to1418 : run data.fast 1388 30 = true := by decide +kernel
private theorem first1418 : run data.fast 0 1418 = true := run_join (n := 1388) (m := 30) first1388 rows1388to1418

theorem equations : run data.test 0 1418 = true := by rw [← data.fast_eq]; exact first1418

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.ChargedB06.D40
